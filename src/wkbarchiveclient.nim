## wkbarchiveclient.nim -- talking to archive peers (`wkbarchive`).
##
## Synchronous and short-timeout, for editors and small apps. A client
## keeps a list of archives (`<data dir>/wkb-dag/archives.txt`, one URL per
## line), posts each record to all of them, and reads from whichever
## answers; comparing state roots across archives shows whether they agree.
## https:// URLs need the program built with -d:ssl.

import std/[httpclient, json, os, sequtils, strutils, uri]
import wkbdag, wkbrecords

type
  ArchiveError* = object of CatchableError
    ## The archive refused (`refused` = true: the ledger said no) or could
    ## not be reached.
    refused*: bool

  ArchiveState* = object
    url*: string
    height*: int
    root*: string
    reviewed*: bool            ## a paper has been reviewed on the DAG

const
  timeoutMs = 5000              ## records, state, mail
  blobTimeoutMs = 120_000       ## one file chunk (up to 8 MB) up or down

proc defaultArchivesPath*(): string =
  getDataDir() / "wkb-dag" / "archives.txt"

proc loadArchives*(path = defaultArchivesPath()): seq[string] =
  ## The archives listed in `path`. A program that runs its own node sets
  ## WKB_ARCHIVES (URLs, comma-separated) to use it instead of the list.
  let env = getEnv("WKB_ARCHIVES")
  if env.len > 0 and path == defaultArchivesPath():
    for url in env.split(','):
      if url.strip.len > 0: result.add url.strip.strip(leading = false, chars = {'/'})
    return
  if fileExists(path):
    for line in lines(path):
      let url = line.strip.strip(leading = false, chars = {'/'})
      if url.len > 0 and not url.startsWith("#"): result.add url

proc saveArchives*(urls: seq[string]; path = defaultArchivesPath()) =
  createDir(path.parentDir)
  writeFile(path, urls.join("\n") & "\n")

proc fail(msg: string; refused = false) {.noreturn.} =
  var e = newException(ArchiveError, msg)
  e.refused = refused
  raise e

proc call(url: string; httpMethod: HttpMethod; body = "";
          headers: seq[(string, string)] = @[]; timeout = timeoutMs): string =
  ## One request; the body of a 2xx answer, else ArchiveError (with the
  ## archive's own error message when it sent one).
  let client = newHttpClient(timeout = timeout)
  try:
    for (k, v) in headers: client.headers[k] = v
    let resp = client.request(url, httpMethod = httpMethod, body = body)
    if resp.code.is2xx: return resp.body
    var msg = resp.status
    try: msg = parseJson(resp.body)["error"].getStr
    except CatchableError: discard
    fail(url & ": " & msg, refused = resp.code == Http422)
  except ArchiveError:
    raise
  except CatchableError as e:
    fail(url & ": " & e.msg)
  finally:
    client.close()

proc callJson(url: string; httpMethod = HttpGet; body = "";
              headers: seq[(string, string)] = @[]): JsonNode =
  let text = call(url, httpMethod, body, headers)
  try: parseJson(text)
  except JsonParsingError: fail(url & ": not JSON")

# -- the log -------------------------------------------------------------------

proc state*(archive: string): ArchiveState =
  let j = callJson(archive & "/state")
  ArchiveState(url: archive, height: j["height"].getInt, root: j["root"].getStr,
               reviewed: j{"reviewed"}.getBool)

proc postRecord*(archive: string; record: JsonNode): string =
  ## Append a record; returns what the archive did. ArchiveError with
  ## `refused` if its ledger refuses the record.
  callJson(archive & "/records", HttpPost, $record)["result"].getStr

proc fetchRecords*(archive: string; since = 0): tuple[records: seq[JsonNode];
                                                     root: string] =
  ## Every record from index `since` on, and the archive's root at the end.
  var at = since
  while true:
    let page = callJson(archive & "/records?since=" & $at)
    for r in page["records"]: result.records.add r
    at += page["records"].len
    result.root = page["root"].getStr
    if page["records"].len == 0 or at >= page["height"].getInt: break

proc pullLedger*(archive: string): tuple[ledger: Ledger; height: int; root: string] =
  ## Replay an archive's whole log locally, and check the root we compute
  ## against the one it claims.
  let (records, claimed) = fetchRecords(archive)
  var root = emptyRoot
  for r in records: root = nextRoot(root, $r)
  if records.len > 0 and root != claimed:
    fail(archive & ": log does not match its state root")
  try:
    result.ledger = replay(records)
  except LedgerError as e:
    fail(archive & ": log does not replay: " & e.msg)
  result.height = records.len
  result.root = root

type
  PaperStatusAnswer* = object
    paperId*, title*, status*: string    ## status: current, under concern, retracted, ...
    concernUntil*: int64                 ## when others may retract it (0: no open concern)
    reasons*: seq[string]                ## why the concern was raised
    answers*: seq[tuple[document, signer: string; at: int64]]  ## the authors' answers

proc paperStatus*(archive: string; doi = ""; dagid = ""): PaperStatusAnswer =
  ## Where a DAG paper stands now, and its open concern if any (paperId ""
  ## if the archive does not know it).
  let q = if doi.len > 0: "doi=" & encodeUrl(doi) else: "dagid=" & encodeUrl(dagid)
  try:
    let j = callJson(archive & "/lookup?" & q)
    result = PaperStatusAnswer(paperId: j["paperId"].getStr, title: j{"title"}.getStr,
      status: j{"status"}.getStr("current"), concernUntil: j{"concernUntil"}.getBiggestInt(0).int64,
      reasons: j{"reasons"}.getElems.mapIt(it.getStr))
    for a in j{"answers"}.getElems:
      result.answers.add (a{"document"}.getStr, a{"signer"}.getStr, a{"at"}.getBiggestInt(0).int64)
  except ArchiveError: discard

proc lookupCitation*(archive: string; doi = ""; dagid = ""):
    tuple[paperId: string; reviewed: bool; status, title: string] =
  ## The DAG paper a DOI or a dag id names on this archive, whether it was
  ## reviewed there (not imported), its status (current, retracted, ...)
  ## and title; paperId "" if none.
  let q = if doi.len > 0: "doi=" & encodeUrl(doi) else: "dagid=" & encodeUrl(dagid)
  try:
    let j = callJson(archive & "/lookup?" & q)
    (j["paperId"].getStr, j{"reviewed"}.getBool, j{"status"}.getStr("current"),
     j{"title"}.getStr)
  except ArchiveError: ("", false, "", "")

type
  ReviewsAnswer* = object
    reviews*: seq[JsonNode]
    committed*: bool
    history*: string          ## the published review history ("" until there is one)
    due*: int64               ## when the review window closes (Unix seconds; 0 when
                              ## not under review or not drawn yet)
    needed*: int              ## acceptances it needs (5 after a rejection)
    contested*: bool          ## a reviewer rejected it
    seats*: int               ## reviewers drawn
    wanted*: int              ## ... and the seats there are (more: the network is too
                              ## small yet, the rest are drawn as people join)
    declined*: bool
    why*: string              ## why it was declined
    final*: bool              ## declined for good (a resubmission declined)
    comesBackAt*: int64       ## when it may come back once (0: it may not)

proc reviewsOf*(archive, paperId: string): ReviewsAnswer =
  ## The review records of a paper on this archive and where its review
  ## stands: committed, its window, the acceptances it needs, declined.
  let j = callJson(archive & "/reviews?paper=" & encodeUrl(paperId))
  result = ReviewsAnswer(reviews: j["reviews"].getElems, committed: j{"committed"}.getBool,
    history: j{"history"}.getStr, due: j{"due"}.getBiggestInt(0).int64,
    needed: j{"needed"}.getInt(3), contested: j{"contested"}.getBool, seats: j{"seats"}.getInt,
    wanted: j{"wanted"}.getInt)
  let c = j{"closed"}
  if not c.isNil and c.kind == JObject and c{"declined"}.getBool:
    result.declined = true
    result.why = c{"why"}.getStr
    result.final = c{"final"}.getBool
    result.comesBackAt = c{"comesBackAt"}.getBiggestInt(0).int64

proc publicationOf*(archive, paperId: string): string =
  ## The archive address of a published paper's page (the text with its
  ## review history), "" until its authors publish it.
  callJson(archive & "/reviews?paper=" & encodeUrl(paperId)){"publication"}.getStr

proc trustOf*(archive, key: string): tuple[trust, unit, floor: int64; eligible: bool] =
  ## A key's IDEBT trust on this archive, out of `unit`, and the floor.
  let j = callJson(archive & "/trust?key=" & encodeUrl(key))
  (j["trust"].getBiggestInt, j["unit"].getBiggestInt, j["floor"].getBiggestInt,
   j["eligible"].getBool)

proc claimable*(archive, tag: string): seq[tuple[paperId, seed: string; amount: int]] =
  ## Published papers holding pay for a reviewer pseudonym (link tag).
  for it in callJson(archive & "/claimable?tag=" & encodeUrl(tag))["papers"]:
    result.add (it["paperId"].getStr, it["seed"].getStr, it["amount"].getInt)

proc unclaimedOf*(archive, paperId: string): int =
  ## How many reviewers of a published paper have not claimed their share
  ## (and so are not named) yet.
  callJson(archive & "/reviews?paper=" & encodeUrl(paperId)){"unclaimed"}.getInt

proc revealedOf*(archive, paperId: string): seq[tuple[tag, key, orcid: string]] =
  ## The reviewers of a published paper who have claimed their pseudonyms.
  let j = callJson(archive & "/reviews?paper=" & encodeUrl(paperId))
  let revealed = j{"revealed"}
  if revealed.isNil or revealed.kind != JObject: return
  for tag, v in revealed.pairs:
    result.add (tag, v{"key"}.getStr, v{"orcid"}.getStr)

proc keysFor*(archive, orcid: string): seq[string] =
  ## The keys declared for an ORCID iD on this archive (revoked ones left out).
  for k in callJson(archive & "/keys?orcid=" & encodeUrl(orcid))["keys"]:
    result.add k.getStr

proc candidacies*(archive, key: string): JsonNode =
  ## Pending papers `key` is a reviewer candidate for, each with its
  ## seed, candidates and ring (`wkbarchive` documents the shape).
  callJson(archive & "/candidacies?key=" & encodeUrl(key))

# -- blobs ---------------------------------------------------------------------

# One blob is one request, so keep it small: files go through `wkbfiles`,
# which stores them as chunks plus a manifest.

proc putBlob*(archive, data: string): string =
  ## Store `data`; returns its hash (the address).
  result = blake2b256(data)
  discard call(archive & "/blobs/" & result, HttpPut, data, timeout = blobTimeoutMs)

proc getBlob*(archive, hash: string): string =
  ## Fetch a blob, checking it is what the hash says.
  result = call(archive & "/blobs/" & hash, HttpGet, timeout = blobTimeoutMs)
  if blake2b256(result) != hash: fail(archive & ": blob does not match its hash")

proc hasBlob*(archive, hash: string): bool =
  ## True if the archive already holds this blob (so it need not be sent).
  try:
    discard call(archive & "/blobs/" & hash, HttpHead)
    true
  except ArchiveError as e:
    if "404" in e.msg or "no such blob" in e.msg: false else: raise e

# -- mailbox -------------------------------------------------------------------

proc sendMail*(archive, recipient, plaintext: string): string =
  ## Seal `plaintext` to `recipient` (a key id) and leave it; returns its id.
  let sealed = seal(recipient, plaintext)
  callJson(archive & "/mailbox/" & recipient, HttpPost, sealed)["id"].getStr

proc listMail*(archive: string; id: Identity): seq[string] =
  for x in callJson(archive & "/mailbox/" & id.keyId)["ids"]: result.add x.getStr

proc readMail*(archive: string; id: Identity; msgId: string): string =
  ## Fetch and open one message for us.
  let sealed = call(archive & "/mailbox/" & id.keyId & "/" & msgId, HttpGet)
  try: id.open(sealed)
  except IdentityError as e: fail(archive & ": " & e.msg)

proc deleteMail*(archive: string; id: Identity; msgId: string) =
  let sig = id.sign("wkb-dag mailbox delete " & id.keyId & " " & msgId)
  discard call(archive & "/mailbox/" & id.keyId & "/" & msgId, HttpDelete,
               headers = @[("X-Wkb-Signature", sig)])
