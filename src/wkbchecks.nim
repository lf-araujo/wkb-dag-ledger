## wkbchecks.nim -- what an archive (or a witness) checks outside the ledger.
##
## Crossref, for the metadata of a cited DOI (an import record), and ORCID,
## for whether a key is listed on its owner's public record ("wkb-dag:<key>")
## and whether that record holds a work added by a trusted source. The
## archive runs these before it takes a record; witnesses run them and
## write the result in their feeds (imports, attestations).

import std/[asyncdispatch, httpclient, json, sequtils, strutils]
import wkbdag, wkbrecords

const checkTimeoutMs* = 15_000

proc crossrefRecord*(doi: string): Future[JsonNode] {.async.} =
  ## The import record for a DOI from Crossref's metadata, or nil.
  let client = newAsyncHttpClient(userAgent = "wkb-dag-archive/0.1")
  try:
    let fut = client.getContent("https://api.crossref.org/works/" & doi)
    if not await fut.withTimeout(checkTimeoutMs): return nil
    let msg = parseJson(fut.read)["message"]
    let titles = msg{"title"}.getElems
    if titles.len == 0: return nil
    var authors, orcids: seq[string]
    for a in msg{"author"}.getElems:
      let name = (a{"given"}.getStr & " " & a{"family"}.getStr).strip
      authors.add(if name.len > 0: name else: a{"name"}.getStr)
      var orcid = a{"ORCID"}.getStr
      let slash = orcid.rfind('/')
      if slash >= 0: orcid = orcid[slash + 1 .. ^1]
      orcids.add orcid
    if authors.len == 0: (authors.add "unknown"; orcids.add "")
    return importRecord(doi.toLowerAscii, titles[0].getStr, authors, orcids)
  except CatchableError:
    return nil
  finally:
    client.close()

proc orcidListsKey*(orcidApi, orcid, key: string): Future[bool] {.async.} =
  ## Whether the public ORCID record lists the key as "wkb-dag:<key>" (the
  ## owner's proof; an invented ORCID iD has no record).
  let client = newAsyncHttpClient(userAgent = "wkb-dag-archive/0.1",
                                  headers = newHttpHeaders({"Accept": "application/json"}))
  try:
    let fut = client.getContent(orcidApi & orcid & "/keywords")
    if not await fut.withTimeout(checkTimeoutMs): return false
    for k in parseJson(fut.read){"keyword"}.getElems:
      if k{"content"}.getStr.strip == "wkb-dag:" & key: return true
    return false
  except CatchableError:
    return false
  finally:
    client.close()

proc orcidHasTrustedWork*(orcidApi, orcid: string): Future[bool] {.async.} =
  ## Whether the ORCID record lists a work added by a trusted source (Crossref,
  ## a publisher, a repository: a member client), not typed in by its owner.
  ## Freshly made ORCID records have none, so farming the faucet with them
  ## gets nothing.
  let client = newAsyncHttpClient(userAgent = "wkb-dag-archive/0.1",
                                  headers = newHttpHeaders({"Accept": "application/json"}))
  try:
    let fut = client.getContent(orcidApi & orcid & "/works")
    if not await fut.withTimeout(checkTimeoutMs): return false
    for g in parseJson(fut.read){"group"}.getElems:
      for w in g{"work-summary"}.getElems:
        let src = w{"source"}
        if not src.isNil and not src{"source-client-id"}.isNil and
           src{"source-client-id"}.kind == JObject:
          return true
    return false
  except CatchableError:
    return false
  finally:
    client.close()

proc orcidCheck*(l: Ledger; orcidApi: string; record: JsonNode): Future[string] {.async.} =
  ## Why a faucet claim or a preprint fails its ORCID checks, or "" if it
  ## passes (or needs none).
  case record{"t"}.getStr
  of rkFaucet:
    let key = record{"to"}.getStr
    let orcid = l.orcidOf(key)
    if orcid.len == 0 or not await orcidListsKey(orcidApi, orcid, key):
      return "the faucet pays a key listed on its ORCID record (keyword wkb-dag:" & key & ")"
    if not await orcidHasTrustedWork(orcidApi, orcid):
      return "the faucet pays ORCID records with at least one work added by Crossref, " &
             "a publisher or a repository (not typed in by hand)"
  of rkPreprint:
    for key in record{"authors"}.getElems.mapIt(it.getStr):
      if key.validOrcid: continue           # no key: an author's consent covers them
      let orcid = l.orcidOf(key)
      if orcid.len == 0 or not await orcidListsKey(orcidApi, orcid, key):
        return "a preprint's authors each list their key on their ORCID record " &
               "(keyword wkb-dag:" & key & ")"
  else: discard
  return ""
