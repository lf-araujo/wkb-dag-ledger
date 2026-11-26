## wkbarchive -- an archive peer: the ledger's log, blobs, and a mailbox.
##
## An archive peer keeps three things for the clients that use it:
##
## 1. *The log* (`log.jsonl`): every ledger record, in order. A record is
##    appended only if it applies to the ledger the log describes
##    (`wkbrecords.applyRecord`), so the archive is also a validator. The
##    state root is a hash chain over the log: two archives agree exactly
##    when their roots at the same height are equal.
## 2. *Blobs by content hash* (`blobs/`): file chunks and file manifests
##    (`wkbfiles`: a file of any size is chunks plus a manifest). Anyone may
##    store one; it is kept under its BLAKE2b-256 hash, so it cannot be
##    swapped. One request carries one chunk; a manifest declaring a file
##    larger than `--max-blob` is refused.
## 3. *A short-lived mailbox* (`mailbox/`): sealed messages for a key
##    (co-author rounds). The archive cannot read them; they expire after
##    `--ttl-days`, and the recipient can delete them with a signature.
##
## When it takes a paper, it first imports every DOI the paper references
## that is not on the DAG yet, with metadata it fetches from Crossref itself
## (title, authors, ORCID iDs): the import records go into the log before
## the paper, so a replay gives the same ledger. Build with -d:ssl.
##
## It also answers the candidacy query: which pending papers is this key
## a reviewer candidate for, with the seed and ring a light peer needs to
## sign its review anonymously.
##
## Plain HTTP: put a TLS reverse proxy (e.g. Caddy) in front of it. Records
## are signed, so the proxy protects privacy (who asks what), not integrity.
##
##   wkbarchive [--dir=DIR] [--port=8470] [--bind=127.0.0.1]
##              [--follow=URL] [--ttl-days=30] [--max-blob=2GB]
##
## API (JSON unless noted):
##   GET    /state                       height, root, papers, pending
##   GET    /records?since=N             up to 1000 records from index N
##   POST   /records                     append one record (422 if refused); a
##                                       mirror forwards it to the archive it
##                                       follows and returns that answer
##   GET    /candidacies?key=KEYID       pending papers KEYID is a candidate for
##   GET    /keys?orcid=ORCID            keys declared for an ORCID iD (not revoked)
##   GET    /trust?key=KEYID             a key's IDEBT trust, and the floor
##   GET    /claimable?tag=link:…        published papers holding pay for a
##                                       reviewer pseudonym (and their seeds)
##   GET    /lookup?doi=DOI | ?dagid=ID  the committed paper a citation names
##   GET    /reviews?paper=ID            the review records of a paper (pending
##                                       or committed), from the log, and when
##                                       its review window closes ("due")
##   PUT    /blobs/HASH                  store bytes whose BLAKE2b-256 is HASH
##   GET    /blobs/HASH                  the bytes (application/octet-stream)
##   HEAD   /blobs/HASH                  200 if held, 404 if not
##   POST   /mailbox/KEYID               leave a sealed message; returns its id
##   GET    /mailbox/KEYID               ids of waiting messages
##   GET    /mailbox/KEYID/ID            one message (bytes)
##   DELETE /mailbox/KEYID/ID            needs X-Wkb-Signature: KEYID's hex
##                                       signature over
##                                       "wkb-dag mailbox delete KEYID ID"

import std/[asynchttpserver, asyncdispatch, httpclient, json, os, parseopt,
            sequtils, strutils, times, uri, tables]
import wkbdag, wkbrecords, wkbfiles

const
  defaultPort = 8470
  maxBodyBytes = chunkSize + 1024 * 1024   ## one chunk (and its nonce) per request
  defaultMaxBlob = 2 * 1024 * 1024 * 1024
  recordsPerPage = 1000
  followSeconds = 30

type
  Archive = ref object
    dir: string
    log: seq[string]            ## the stored text of each record
    roots: seq[string]          ## root after each record
    ledger: Ledger
    ttl: Duration
    lastPrune: Time
    follow: string              ## URL of an archive we mirror, or ""
    maxBlob: int                ## largest file a manifest may declare
    orcidApi: string            ## ORCID's public API (--orcid-api: a stand-in)

proc note(msg: string) =
  echo now().format("yyyy-MM-dd HH:mm:ss"), "  ", msg

proc logPath(a: Archive): string = a.dir / "log.jsonl"
proc blobDir(a: Archive): string = a.dir / "blobs"
proc mailDir(a: Archive): string = a.dir / "mailbox"

proc root(a: Archive): string =
  if a.roots.len == 0: emptyRoot else: a.roots[^1]

# -- the log -------------------------------------------------------------------

proc load(a: Archive) =
  ## Replay the log on disk. A record that no longer applies stops the
  ## replay: the log is then cut there (and the rest kept beside it).
  createDir(a.dir)
  createDir(a.blobDir)
  createDir(a.mailDir)
  if not fileExists(a.logPath): return
  var lines: seq[string]
  for line in lines(a.logPath):
    if line.len > 0: lines.add line
  for i, line in lines:
    try:
      discard a.ledger.applyRecord(parseJson(line), first = a.log.len == 0)
    except LedgerError, JsonParsingError, KeyError:
      note "log stops applying at record " & $i & ": " & getCurrentExceptionMsg()
      writeFile(a.logPath & ".rejected", lines[i .. ^1].join("\n") & "\n")
      writeFile(a.logPath, lines[0 ..< i].join("\n") & (if i > 0: "\n" else: ""))
      break
    a.log.add line
    a.roots.add nextRoot(a.root, line)
  note "loaded " & $a.log.len & " records, root " & a.root

proc append(a: Archive; j: JsonNode): string =
  ## Apply and store one record; returns what happened. Raises LedgerError
  ## if the ledger refuses it (nothing is stored then). The archive that
  ## orders the log stamps each record with the time it took it ("at",
  ## never earlier than the previous one); a mirror keeps the stamp.
  if j.kind == JObject and not j.hasKey("at"):
    j["at"] = %max(a.ledger.now, int64(epochTime()))
  let line = $j
  var l = a.ledger
  result = l.applyRecord(j, first = a.log.len == 0)
  let f = open(a.logPath, fmAppend)
  try:
    f.writeLine line
    f.flushFile
  finally:
    f.close
  a.ledger = l
  a.log.add line
  a.roots.add nextRoot(a.root, line)

# -- helpers -------------------------------------------------------------------

proc safeName(s: string): bool =
  ## Hex, digits and dashes only: safe as a file name.
  s.len in 1 .. 128 and s.allCharsInSet(HexDigits + {'-'})

proc keyDir(a: Archive; key: string): string =
  ## The mailbox folder of a key id ("ed25519:<hex>" -> mailbox/<hex>).
  a.mailDir / key[key.find(':') + 1 .. ^1]

proc queryParam(req: Request; name: string): string =
  for k, v in decodeQuery(req.url.query):
    if k == name: return v

proc jsonReply(req: Request; code: HttpCode; j: JsonNode) {.async.} =
  await req.respond(code, $j, newHttpHeaders({"Content-Type": "application/json"}))

proc errorReply(req: Request; code: HttpCode; msg: string) {.async.} =
  await req.jsonReply(code, %*{"error": msg})

proc pruneMailbox(a: Archive) =
  ## Drop messages older than the TTL (at most once an hour).
  if getTime() - a.lastPrune < initDuration(hours = 1): return
  a.lastPrune = getTime()
  for kind, box in walkDir(a.mailDir):
    if kind != pcDir: continue
    for k, f in walkDir(box):
      if k == pcFile and getTime() - getLastModificationTime(f) > a.ttl:
        removeFile(f)

# -- on-demand import from Crossref ----------------------------------------------

const crossrefTimeoutMs = 15_000

proc crossrefRecord(doi: string): Future[JsonNode] {.async.} =
  ## The import record for a DOI from Crossref's metadata, or nil.
  let client = newAsyncHttpClient(userAgent = "wkb-dag-archive/0.1")
  try:
    let fut = client.getContent("https://api.crossref.org/works/" & doi)
    if not await fut.withTimeout(crossrefTimeoutMs): return nil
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

proc orcidListsKey(orcidApi, orcid, key: string): Future[bool] {.async.} =
  ## Whether the public ORCID record lists the key as "wkb-dag:<key>" (the
  ## owner's proof; an invented ORCID iD has no record).
  let client = newAsyncHttpClient(userAgent = "wkb-dag-archive/0.1",
                                  headers = newHttpHeaders({"Accept": "application/json"}))
  try:
    let fut = client.getContent(orcidApi & orcid & "/keywords")
    if not await fut.withTimeout(crossrefTimeoutMs): return false
    for k in parseJson(fut.read){"keyword"}.getElems:
      if k{"content"}.getStr.strip == "wkb-dag:" & key: return true
    return false
  except CatchableError:
    return false
  finally:
    client.close()

proc orcidHasTrustedWork(orcidApi, orcid: string): Future[bool] {.async.} =
  ## Whether the ORCID record lists a work added by a trusted source (Crossref,
  ## a publisher, a repository: a member client), not typed in by its owner.
  ## Freshly made ORCID records have none, so farming the faucet with them
  ## gets nothing.
  let client = newAsyncHttpClient(userAgent = "wkb-dag-archive/0.1",
                                  headers = newHttpHeaders({"Accept": "application/json"}))
  try:
    let fut = client.getContent(orcidApi & orcid & "/works")
    if not await fut.withTimeout(crossrefTimeoutMs): return false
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

proc importReferences(a: Archive; paper: JsonNode) {.async.} =
  ## Import the paper's DOIs that are not on the DAG yet (in parallel).
  var dois: seq[string]
  for r in paper{"references"}.getElems:
    let doi = r{"doi"}.getStr.toLowerAscii
    if doi.len > 0 and doi notin dois and not a.ledger.genesisDoi.hasKey(doi):
      dois.add doi
  if dois.len == 0: return
  var futs: seq[Future[JsonNode]]
  for doi in dois: futs.add crossrefRecord(doi)
  let records = await all(futs)
  var n = 0
  for rec in records:
    if rec.isNil: continue
    try:
      discard a.append(rec)
      inc n
    except LedgerError:
      discard                      # imported meanwhile
  note "imported " & $n & "/" & $dois.len & " cited DOIs from Crossref"

# -- handlers ------------------------------------------------------------------

proc candidacies(a: Archive; key: string): JsonNode =
  var papers = newJArray()
  for reg in a.ledger.pending:
    if key in reg.candidates:
      var entry = paperRecord(reg.paper, reg.extensions)
      entry["seed"] = %reg.seed
      entry["height"] = %reg.height
      entry["candidates"] = %reg.candidates
      entry["revision"] = %reg.revision
      entry["due"] = %reg.reviewDue(a.ledger)
      entry["byField"] = %reg.byField
      entry["warnings"] = %a.ledger.citationWarnings(reg.paper)
      entry["response"] = %(if reg.responses.len > 0: reg.responses[^1] else: "")
      var ring: seq[string]
      for p in a.ledger.ringOf(reg, reg.candidates.len): ring.add p.ringKeyId
      entry["ring"] = %ring
      papers.add entry
  %*{"height": a.log.len, "root": a.root, "papers": papers}

proc handle(a: Archive; req: Request) {.async, gcsafe.} =
  let parts = req.url.path.strip(chars = {'/'}).split('/')
  try:
    case parts[0]
    of "state":
      await req.jsonReply(Http200, %*{"height": a.log.len, "root": a.root,
        "papers": a.ledger.papers.len, "pending": a.ledger.pending.len,
        "preprints": a.ledger.preprints.len,
        "reviewed": a.ledger.hasReviewedPaper})
    of "records":
      if req.reqMethod == HttpGet:
        let sinceText = req.queryParam("since")
        let since = if sinceText.len == 0: 0 else: max(0, parseInt(sinceText))
        var recs = newJArray()
        for i in since ..< min(a.log.len, since + recordsPerPage):
          recs.add parseJson(a.log[i])
        await req.jsonReply(Http200, %*{"since": since, "height": a.log.len,
          "root": a.root, "records": recs})
      elif req.reqMethod == HttpPost:
        if a.follow.len > 0:
          # a mirror forwards posts to the archive it follows (which sets
          # the one order) and answers with its answer; the record reaches
          # this mirror's log through the follow loop
          let client = newAsyncHttpClient()
          try:
            let resp = await client.request(a.follow & "/records", httpMethod = HttpPost,
                                            body = req.body)
            let body = await resp.body
            await req.respond(resp.code, body,
                              newHttpHeaders({"Content-Type": "application/json"}))
          except CatchableError as e:
            await req.errorReply(Http502, "the archive this one mirrors (" & a.follow &
                                 ") cannot be reached: " & e.msg)
          finally:
            client.close()
          return
        let record = parseJson(req.body)
        if record{"t"}.getStr == rkFaucet and a.ledger.requireSignatures:
          # the faucet pays once per ORCID iD; only if the key is on that
          # ORCID record (so invented or borrowed ORCID iDs get nothing)
          let key = record{"to"}.getStr
          let orcid = a.ledger.orcidOf(key)
          if orcid.len == 0 or not await orcidListsKey(a.orcidApi, orcid, key):
            await req.errorReply(Http422, "the faucet pays a key listed on its " &
              "ORCID record (keyword wkb-dag:" & key & ")")
            return
          if not await orcidHasTrustedWork(a.orcidApi, orcid):
            await req.errorReply(Http422, "the faucet pays ORCID records with at least one " &
              "work added by Crossref, a publisher or a repository (not typed in by hand)")
            return
        if record{"t"}.getStr == rkPreprint and a.ledger.requireSignatures:
          # a preprint names its authors publicly: each one's key must be on
          # their own ORCID record (no posting under someone else's name)
          for key in record{"authors"}.getElems.mapIt(it.getStr):
            if key.validOrcid: continue    # no key: an author's consent covers them
            let orcid = a.ledger.orcidOf(key)
            if orcid.len == 0 or not await orcidListsKey(a.orcidApi, orcid, key):
              await req.errorReply(Http422, "a preprint's authors each list their key " &
                "on their ORCID record (keyword wkb-dag:" & key & ")")
              return
        if record{"t"}.getStr == rkPaper:
          await a.importReferences(record)
        elif record{"t"}.getStr == rkRevision and not record{"paper"}.isNil:
          await a.importReferences(record["paper"])
        let what = a.append(record)
        note what
        await req.jsonReply(Http200, %*{"index": a.log.len - 1, "root": a.root,
                                        "result": what})
      else:
        await req.errorReply(Http405, "GET or POST")
    of "reviews":
      let pid = req.queryParam("paper")
      var reviews = newJArray()
      var committed = a.ledger.isCommitted(pid)
      for line in a.log:
        if "\"dag-review\"" notin line or pid notin line: continue
        let j = parseJson(line)
        if j{"t"}.getStr == rkReview and j{"paperId"}.getStr == pid: reviews.add j
      # once a reviewer has claimed their pseudonym (after publication),
      # who they are: their key and its ORCID iD
      var revealed = newJObject()
      for slot, key in a.ledger.revealed:
        let bar = slot.find('|')
        if bar > 0 and slot[0 ..< bar] == pid:
          revealed[slot[bar + 1 .. ^1]] = %*{"key": key, "orcid": a.ledger.orcidOf(key)}
      var due = 0'i64                     # when the review window closes
      var extensions = 0
      for reg in a.ledger.pending:
        if reg.paper.id == pid:
          due = reg.reviewDue(a.ledger)
          extensions = reg.extensions
      var unclaimed = 0                   # reviewers' shares still held
      for slot in a.ledger.heldReviews.keys:
        if slot.startsWith(pid & "|"): inc unclaimed
      await req.jsonReply(Http200, %*{"paper": pid, "committed": committed,
                                      "unclaimed": unclaimed,
                                      "due": due, "extensions": extensions,
                                      "reviews": reviews,
                                      "history": a.ledger.histories.getOrDefault(pid),
                                      "publication": a.ledger.publications.getOrDefault(pid),
                                      "revealed": revealed})
    of "lookup":
      let doi = req.queryParam("doi").toLowerAscii
      let dagid = req.queryParam("dagid")
      var pid = ""
      if doi.len > 0 and a.ledger.genesisDoi.hasKey(doi): pid = a.ledger.genesisDoi[doi]
      elif dagid.len > 0 and a.ledger.isCommitted(dagid): pid = dagid
      elif doi.len > 0:
        for id, p in a.ledger.papers:          # a committed paper cited by DOI
          for c in p.citations:
            if c.doi == doi and a.ledger.isCommitted(c.paperId): pid = c.paperId
      if pid.len == 0:
        await req.errorReply(Http404, "not on the DAG"); return
      await req.jsonReply(Http200, %*{"paperId": pid, "doi": doi,
                                      "reviewed": not a.ledger.papers[pid].imported,
                                      "status": $a.ledger.status(pid),
                                      "title": a.ledger.papers[pid].title})
    of "claimable":
      let tag = req.queryParam("tag")
      var items = newJArray()
      for slot, amount in a.ledger.heldReviews:
        let bar = slot.find('|')
        if bar > 0 and slot[bar + 1 .. ^1] == tag:
          let pid = slot[0 ..< bar]
          items.add %*{"paperId": pid, "seed": a.ledger.seeds.getOrDefault(pid),
                       "amount": amount}
      await req.jsonReply(Http200, %*{"tag": tag, "papers": items})
    of "trust":
      let key = req.queryParam("key")
      let score = a.ledger.trustScores().getOrDefault(key)
      await req.jsonReply(Http200, %*{"key": key, "trust": score,
        "unit": trustUnit, "floor": a.ledger.trustFloor,
        "eligible": a.ledger.trustFloor == 0 or score >= a.ledger.trustFloor})
    of "keys":
      let orcid = req.queryParam("orcid")
      var keys: seq[string]
      for k in a.ledger.keysOf(orcid):
        if not a.ledger.isRevoked(k): keys.add k
      await req.jsonReply(Http200, %*{"orcid": orcid, "keys": keys})
    of "candidacies":
      let key = req.queryParam("key")
      if not key.isKeyId:
        await req.errorReply(Http400, "key must be a key id"); return
      await req.jsonReply(Http200, a.candidacies(key))
    of "blobs":
      if parts.len != 2 or not safeName(parts[1]):
        await req.errorReply(Http400, "blobs/<hash>"); return
      let path = a.blobDir / parts[1]
      if req.reqMethod == HttpHead:
        await req.respond(if fileExists(path): Http200 else: Http404, "")
      elif req.reqMethod == HttpPut:
        if blake2b256(req.body) != parts[1]:
          await req.errorReply(Http422, "content does not match its hash"); return
        if req.body.startsWith("{\"t\":\"wkb-file\""):
          let declared = try: parseJson(req.body){"size"}.getInt except CatchableError: 0
          if declared > a.maxBlob:
            await req.errorReply(Http413, "file larger than this archive takes (" &
                                 $(a.maxBlob div (1024 * 1024)) & " MB)"); return
        if not fileExists(path): writeFile(path, req.body)
        await req.jsonReply(Http200, %*{"hash": parts[1]})
      elif req.reqMethod == HttpGet:
        if not fileExists(path):
          await req.errorReply(Http404, "no such blob"); return
        await req.respond(Http200, readFile(path),
          newHttpHeaders({"Content-Type": "application/octet-stream"}))
      else:
        await req.errorReply(Http405, "GET, HEAD or PUT")
    of "mailbox":
      if parts.len < 2 or not parts[1].isKeyId:
        await req.errorReply(Http400, "mailbox/<key id>"); return
      let box = a.keyDir(parts[1])
      if parts.len == 2 and req.reqMethod == HttpPost:
        a.pruneMailbox()
        createDir(box)
        let id = $(epochTime() * 1000).int64 & "-" & blake2b256(req.body)[0 ..< 16]
        writeFile(box / id, req.body)
        await req.jsonReply(Http200, %*{"id": id})
      elif parts.len == 2 and req.reqMethod == HttpGet:
        var ids: seq[string]
        if dirExists(box):
          for k, f in walkDir(box):
            if k == pcFile: ids.add f.extractFilename
        await req.jsonReply(Http200, %*{"ids": ids})
      elif parts.len == 3 and safeName(parts[2]):
        let path = box / parts[2]
        if not fileExists(path):
          await req.errorReply(Http404, "no such message"); return
        if req.reqMethod == HttpGet:
          await req.respond(Http200, readFile(path),
            newHttpHeaders({"Content-Type": "application/octet-stream"}))
        elif req.reqMethod == HttpDelete:
          let sig = req.headers.getOrDefault("X-Wkb-Signature")
          if not verify(parts[1], "wkb-dag mailbox delete " & parts[1] & " " &
                        parts[2], sig):
            await req.errorReply(Http403, "signature does not verify"); return
          removeFile(path)
          await req.jsonReply(Http200, %*{"deleted": parts[2]})
        else:
          await req.errorReply(Http405, "GET or DELETE")
      else:
        await req.errorReply(Http400, "mailbox/<key id>[/<id>]")
    else:
      await req.errorReply(Http404, "unknown path")
  except LedgerError as e:
    await req.errorReply(Http422, e.msg)
  except JsonParsingError, ValueError, KeyError:
    await req.errorReply(Http400, getCurrentExceptionMsg())
  except IOError, OSError:
    await req.errorReply(Http500, getCurrentExceptionMsg())

# -- mirroring -----------------------------------------------------------------

proc followLoop(a: Archive) {.async.} =
  ## Mirror another archive: fetch its new records and apply them. A record
  ## that does not apply here means the two have diverged: stop and say so.
  let client = newAsyncHttpClient()
  while true:
    try:
      let resp = await client.getContent(a.follow & "/records?since=" & $a.log.len)
      let j = parseJson(resp)
      for r in j["records"]:
        note "mirror: " & a.append(r)
      if a.log.len == j["height"].getInt and a.root != j["root"].getStr:
        note "DIVERGED from " & a.follow & " at height " & $a.log.len &
             " (root " & a.root & " vs " & j["root"].getStr & "); no longer following"
        return
    except LedgerError as e:
      note "DIVERGED from " & a.follow & ": " & e.msg & "; no longer following"
      return
    except CatchableError as e:
      note "mirror: " & a.follow & " unreachable (" & e.msg & ")"
    await sleepAsync(followSeconds * 1000)

# -- main ----------------------------------------------------------------------

proc main() =
  let a = Archive(dir: getDataDir() / "wkb-archive", ttl: initDuration(days = 30),
                  maxBlob: defaultMaxBlob, orcidApi: "https://pub.orcid.org/v3.0/")
  var port = defaultPort
  var address = "127.0.0.1"
  for kind, key, val in getopt():
    case key
    of "dir": a.dir = val
    of "port": port = parseInt(val)
    of "bind": address = val
    of "follow": a.follow = val.strip(leading = false, chars = {'/'})
    of "orcid-api": a.orcidApi = (if val.endsWith("/"): val else: val & "/")
    of "ttl-days": a.ttl = initDuration(days = parseInt(val))
    of "max-blob":
      let v = val.toUpperAscii.strip(chars = {'B'})
      let mult = case (if v.len > 0: v[^1] else: ' ')
        of 'K': 1024
        of 'M': 1024 * 1024
        of 'G': 1024 * 1024 * 1024
        else: 1
      a.maxBlob = parseInt(if mult > 1: v[0 ..< ^1] else: v) * mult
    of "help", "h":
      echo "wkbarchive [--dir=DIR] [--port=8470] [--bind=127.0.0.1] " &
           "[--follow=URL] [--ttl-days=30] [--max-blob=2GB] [--orcid-api=URL]"
      quit 0
    else:
      quit "unknown option: " & key
  a.load()
  if a.follow.len > 0:
    asyncCheck a.followLoop()
  let server = newAsyncHttpServer(maxBody = maxBodyBytes)
  note "archive " & a.dir & " on http://" & address & ":" & $port
  proc cb(req: Request) {.async, gcsafe.} = await a.handle(req)
  waitFor server.serve(Port(port), cb, address)

when isMainModule:
  main()
