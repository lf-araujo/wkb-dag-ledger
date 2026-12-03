## dag_ledger.nim -- the citation-graph DAG ledger as editor verbs.
##
## Papers are org files (org-babel, not LaTeX). The title comes from
## #+TITLE:, authors from #+AUTHOR:, and citations from [[cite:key]]
## links resolved against the ledger's genesis registry or a .bib file.
## The DAG ID lives in a #+DAG_ID: header once committed.
##
## Ctl verbs:
##   dag-identity [orcid]             -- create (with an ORCID iD) or show your
##                                       signing key, and declare it on the ledger
##   dag-init <supply> <id1,id2,...> [--signed] [--rule] [--draw=K/min]
##                                     -- create a ledger with founding members
##                                        ("me" = your key); --signed requires
##                                        signed reviews and sign-offs; --rule
##                                        draws K reviewer candidates per paper
##                                        (waiting below min)
##                                        --funders=me,key2 --allocation=N
##                                        --fquorum=N: the DAG funder's keys, the
##                                        treasury's genesis coins, signatures a
##                                        spend needs; --council=25/9/10/500:
##                                        seats/quorum/years/papers to mature
##   dag-preprint                      -- post the buffer as a preprint: signed
##                                        off and timestamped, not reviewed
##   dag-withdraw <paperId>            -- take your paper out of review
##   dag-stand <term>                  -- stand for the treasury council
##   dag-transfer <from|me> <to> <amount> -- move coins (signed on a signed ledger)
##   dag-treasury sign <to> <amount>   -- a funder's/councillor's signature for
##                                        the treasury's next transfer (key:sig)
##   dag-treasury send <to> <amount> <key:sig>...
##                                     -- post it once a quorum has signed
##   dag-candidates <paperId>          -- the candidate set of a pending paper,
##                                        verified against the ledger
##   dag-extend <paperId>              -- draw K more candidates
##   dag-import <doi> <title>          -- import a traditional paper by DOI
##   dag-signoff                      -- sign off the current org buffer as its
##                                       co-author (the paper id it would submit as)
##   dag-submit                       -- submit the current org buffer as a paper;
##                                       on a --signed ledger every author must
##                                       have signed off this exact version
##   dag-review <paperId> <accept|reject|sendback|abstain>
##                                     -- review a pending paper, signed with your
##                                        key (without one: git user.name, unsigned);
##                                        on a --rule ledger ring-signed, anonymous
##   dag-status                        -- ledger summary
##   dag-pending                       -- list pending registrations
##   dag-citedby <paperId>             -- who cites this paper
##   dag-bib <paperId>                 -- generate the BibTeX entry
##   dag-sync                          -- request the full ledger from the host
##   dag-archives [add|remove <url>]   -- the archive peers records are posted to
##   dag-pull                          -- replace the ledger with an archive's,
##                                        replayed and checked here
##   request-review [--due=YYYY-MM-DD] -- send this version (Word copy and org
##                                        text) to the co-authors, a new round
##                                        each time
##   dag-mail                          -- collect co-author mail: replies are
##                                        saved next to the manuscript, requests
##                                        in <data dir>/wkb-dag/inbox/
##   review-reply [--signoff]          -- in a request's copy: send it back,
##                                        signing off the version asked about
##   dag-attach <file> [--encrypt]     -- store a data file on the archives (any
##                                        size); prints its wkb:<address> to cite
##                                        (and, encrypted, the key to share)
##   dag-fetch <wkb:address> <dest> [key]
##                                     -- fetch a stored file
##
## Archives: every record this editor makes (genesis, declarations,
## imports, sign-offs, submissions, reviews, extensions) is also posted to
## each archive in <data dir>/wkb-dag/archives.txt; see src/wkbarchive.nim.
##
## Review channel: DAG messages travel over the collab session as their own
## message kinds (dag-paper, dag-review, dag-declaration, dag-signoff,
## dag-extend, dag-sync-request, dag-ledger),
## registered with tox_collab's channel API, which knows nothing about them.
## The host relays papers and reviews to the other guests.

import wkbcore
import wkbdag
import wkbbib
import wkbrecords, wkbarchiveclient, wkbmail, wkbfiles
import tox_collab           # requires the collab package: the review channel
import std/[os, strutils, tables, json, sequtils, times]

var ledger*: Ledger
var dagReady* = false

# -- wire format -----------------------------------------------------------------
proc toArchives(record: JsonNode): string =
  ## Post a record to every configured archive; "" if all took it, else a
  ## note of which refused or could not be reached.
  var notes: seq[string]
  for url in loadArchives():
    try: discard postRecord(url, record)
    except ArchiveError as e:
      notes.add (if e.refused: "refused by " else: "not sent to ") & e.msg
  if notes.len > 0: " [archives: " & notes.join("; ") & "]" else: ""

proc publish(record: JsonNode): string =
  ## A record goes to the collab peers and to the archives.
  collabBroadcast(record)
  toArchives(record)

proc ledgerJson(l: Ledger): JsonNode =
  var papers = newJArray()
  for pid, p in l.papers:
    papers.add %*{"id": p.id, "title": p.title, "authors": p.authors, "fee": p.fee,
                  "content": p.content, "blob": p.blob, "citations": p.citations.mapIt(%*{"paperId": it.paperId, "doi": it.doi})}
  var balances = newJObject()
  for id, bal in l.balances: balances[id] = newJInt(bal)
  var genesis = newJObject()
  for doi, pid in l.genesisDoi: genesis[doi] = newJString(pid)
  var signoffs = newJArray()
  for _, list in l.signoffs:
    for s in list: signoffs.add signoffRecord(s)
  var edges = newJArray()
  for e in l.edges:
    edges.add %*{"kind": $e.kind, "target": e.target, "issuers": e.issuers,
                 "reason": e.reason, "replacement": e.replacement}
  %*{"t": "dag-ledger", "papers": papers, "balances": balances, "genesis": genesis,
     "order": l.order.mapIt(newJString(it)), "founders": l.founders,
     "edges": edges, "signoffs": signoffs, "byRule": l.byRule,
     "drawSize": l.drawSize, "drawMin": l.drawMin, "requireSignatures": l.requireSignatures,
     "declarations": toSeq(l.declarations.values).mapIt(
       %*{"orcid": it.orcid, "key": it.key, "issued": it.issued, "ring": it.ring,
          "sig": it.sig})}

proc citationsOf(j: JsonNode): seq[Citation] =
  for c in j["citations"]:
    result.add Citation(paperId: c["paperId"].getStr(), doi: c["doi"].getStr())

proc myKeyId(): string   # this machine's key id, "" without one (below)

proc onDagPaper(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## A paper submitted for review: relay it (host), add it to our pending
  ## list. With assignment by rule we draw its candidates ourselves (the
  ## same draw every peer makes) and say so if we are one of them.
  relay(j)
  try:
    let p = Paper(id: j["id"].getStr(), title: j["title"].getStr(),
                  authors: j["authors"].mapIt(it.getStr()),
                  citations: citationsOf(j), fee: defaultFee,
                  content: j{"content"}.getStr(), blob: j{"blob"}.getStr())
    if not ledger.isCommitted(p.id) and not ledger.pending.anyIt(it.paper.id == p.id):
      ledger.queue(p)
      let ext = j{"extensions"}.getInt()
      if ext > 0 and ledger.pending[^1].candidates.len > 0:
        ledger.pending[^1].extensions = ext
        discard ledger.drawCandidates(ledger.pending[^1])
      let review = "wkbenchless ctl dag-review " & p.id[0 ..< 8] & " accept"
      app.msg =
        if not ledger.byRule: "dag: paper for review -- '" & p.title & "' -- " & review
        elif myKeyId().len > 0 and myKeyId() in ledger.pending[^1].candidates:
          "dag: you are a reviewer candidate for '" & p.title & "' -- " & review
        elif ledger.pending[^1].candidates.len == 0:
          "dag: '" & p.title & "' submitted; waiting for a larger reviewer pool"
        else: "dag: '" & p.title & "' submitted; reviewers drawn"
  except CatchableError:
    app.msg = "dag: malformed dag-paper message"

proc onDagReview(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## A review: relay it (host), apply it, commit when the threshold is met.
  relay(j)
  try:
    let pid = j["paperId"].getStr()
    let verdict = case j["verdict"].getStr()
      of "rvAccept": rvAccept
      of "rvReject": rvReject
      of "rvSendBack": rvSendBack
      of "rvAbstain": rvAbstain
      else: rvAccept
    ledger.addReview(pid, Review(paperId: pid, reviewerId: j["reviewer"].getStr(),
                                 verdict: verdict, comment: j{"comment"}.getStr(),
                                 signature: j{"signature"}.getStr(),
                                 ringSize: j{"ringSize"}.getInt()))
    for i in 0 ..< ledger.pending.len:
      if ledger.pending[i].paper.id == pid:
        if ledger.readyToCommit(ledger.pending[i]):
          var reg = ledger.pending[i]
          ledger.commit(reg)
          app.msg = "dag: committed '" & reg.paper.title & "'"
        else:
          app.msg = "dag: review (" & $ledger.pending[i].acceptCount &
                    "/" & $minReviewers & ")"
        break
  except LedgerError as e:
    app.msg = "dag review: " & e.msg
  except KeyError:
    app.msg = "dag: malformed dag-review message"

proc onDagSyncRequest(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## A guest asks for the whole ledger: the host answers.
  if isHost and dagReady:
    reply(ledgerJson(ledger))
    for reg in ledger.pending: reply(paperRecord(reg.paper, reg.extensions))

proc onDagLedger(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## The host's whole ledger: a guest replaces its own with it.
  if isHost: return
  try:
    var l = Ledger(supply: 0)
    for p in j["papers"]:
      let paper = Paper(id: p["id"].getStr(), title: p["title"].getStr(),
                        authors: p["authors"].mapIt(it.getStr()),
                        citations: citationsOf(p), fee: p["fee"].getInt(),
                        content: p{"content"}.getStr(),
                        blob: p{"blob"}.getStr())
      l.papers[paper.id] = paper
    for k, v in j["balances"]: l.balances[k] = v.getInt()
    for k, v in j["genesis"]: l.genesisDoi[k] = v.getStr()
    for o in j["order"]: l.order.add o.getStr()
    for f in j{"founders"}.getElems(): l.founders.add f.getStr()
    for e in j{"edges"}.getElems():
      l.edges.add StatusEdge(kind: parseEnum[StatusKind](e["kind"].getStr()),
                             target: e["target"].getStr(),
                             issuers: e["issuers"].mapIt(it.getStr()),
                             reason: e{"reason"}.getStr(),
                             replacement: e{"replacement"}.getStr())
    l.requireSignatures = j{"requireSignatures"}.getBool()
    l.byRule = j{"byRule"}.getBool()
    l.drawSize = j{"drawSize"}.getInt(defaultDrawSize)
    l.drawMin = j{"drawMin"}.getInt(defaultDrawMin)
    for d in j{"declarations"}.getElems():
      try:
        l.recordDeclaration(Declaration(orcid: d["orcid"].getStr(),
                                        key: d["key"].getStr(),
                                        issued: d["issued"].getStr(),
                                        ring: d{"ring"}.getStr(),
                                        sig: d["sig"].getStr()))
      except LedgerError:
        discard                     # an invalid declaration is not adopted
    for s in j{"signoffs"}.getElems():
      try: l.recordSignoff(signoffOf(s))
      except LedgerError: discard   # nor an invalid sign-off
    ledger = l
    dagReady = true
    app.msg = "dag: synced (" & $l.papers.len & " papers)"
  except KeyError, ValueError:
    app.msg = "dag: malformed dag-ledger message"

# -- this machine's identity ---------------------------------------------------
var
  myIdentity: Identity
  haveIdentity = false

proc loadMyIdentity(): bool =
  ## Load the shared key (wkbenchless and Cartouche use the same file) once.
  if not haveIdentity and fileExists(defaultIdentityPath()):
    try:
      myIdentity = loadIdentity(defaultIdentityPath())
      haveIdentity = true
    except IdentityError:
      discard
  haveIdentity

proc myKeyId(): string =
  if loadMyIdentity(): myIdentity.keyId else: ""

proc onDagExtend(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## Another peer extended a paper's draw: do the same.
  relay(j)
  if not dagReady: return
  try:
    let pid = j["paperId"].getStr()
    ledger.extendDraw(pid)
    app.msg = "dag: reviewer draw extended for " & pid[0 ..< 8] &
              (if myKeyId().len > 0 and myKeyId() in ledger.candidatesOf(pid):
                 " -- you are now a candidate" else: "")
  except LedgerError as e:
    app.msg = "dag extend: " & e.msg
  except KeyError:
    app.msg = "dag: malformed dag-extend message"

proc declareMine(): string =
  ## Record this machine's declaration on the ledger and send it to peers.
  let d = myIdentity.declare(now().format("yyyy-MM-dd"))
  ledger.recordDeclaration(d)
  "declared " & d.orcid & " -> " & d.key[0 ..< 20] & "…" & publish(declarationRecord(d))

proc onDagDeclaration(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## A peer's "this ORCID iD controls this key": relay it, record it if valid.
  relay(j)
  if not dagReady: return
  try:
    ledger.recordDeclaration(Declaration(orcid: j["orcid"].getStr(),
                                         key: j["key"].getStr(),
                                         issued: j["issued"].getStr(),
                                         ring: j{"ring"}.getStr(),
                                         sig: j["sig"].getStr()))
    app.msg = "dag: " & j["orcid"].getStr() & " declared a key"
  except LedgerError as e:
    app.msg = "dag declaration refused: " & e.msg
  except KeyError:
    app.msg = "dag: malformed dag-declaration message"

proc onDagSignoff(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## A co-author's sign-off: relay it, record it if it verifies.
  relay(j)
  if not dagReady: return
  try:
    let s = signoffOf(j)
    ledger.recordSignoff(s)
    let who = ledger.orcidOf(s.signer)
    app.msg = "dag: sign-off from " & (if who.len > 0: who else: s.signer[0 ..< 20]) &
              " on " & s.paperId[0 ..< 8]
  except LedgerError as e:
    app.msg = "dag sign-off refused: " & e.msg
  except KeyError:
    app.msg = "dag: malformed dag-signoff message"

proc dagStatus(app: App; connected: bool; base: Color): Color =
  ## The collab status circle: yellow while papers wait for review, red when
  ## one was sent back or rejected.
  result = base
  if dagReady and ledger.pending.len > 0:
    result = color(0xe0, 0xc0, 0x00)
    for reg in ledger.pending:
      if reg.reviews.anyIt(it.verdict in {rvSendBack, rvReject}):
        return color(0xe0, 0x40, 0x40)

# -- org header extraction -----------------------------------------------------
proc orgHeader*(text: string; name: string): string =
  ## Extract a #+NAME: value from the first ~30 lines of an org file.
  for ln in text.splitLines():
    if ln.len > 0 and ln[0] != '#': break
    if ln.toLowerAscii().startsWith("#+" & name.toLowerAscii() & ":"):
      return ln[name.len + 3 ..^ 1].strip()
  ""

proc orgAuthors*(text: string): seq[string] =
  ## Parse #+AUTHOR: "Alice Smith, Bob Jones" or "Alice Smith and Bob Jones".
  let raw = text.orgHeader("AUTHOR")
  if raw.len == 0: return
  for a in raw.split(","):
    for b in a.split(" and "):
      let c = b.strip
      if c.len > 0: result.add c

proc orgCiteKeys*(text: string): seq[string] =
  ## Extract all [[cite:key]] links from the buffer text.
  var i = 0
  while true:
    let start = text.find("[[cite:", i)
    if start < 0: break
    let close = text.find("]]", start)
    if close < 0: break
    let key = text[start + 7 ..< close].strip
    if key.len > 0 and key notin result: result.add key
    i = close + 2

# -- paper extraction from the current buffer ----------------------------------
proc extractPaper*(app: App): tuple[title: string; authors: seq[string];
                                     citeKeys: seq[string]] =
  let text = app.ed.fullText()
  result.title = text.orgHeader("TITLE")
  result.authors = text.orgAuthors()
  result.citeKeys = text.orgCiteKeys()

proc resolveCitations*(l: Ledger; citeKeys: seq[string]): seq[Citation] =
  ## Resolve cite keys to DAG citations. Supports:
  ##   [[cite:dag:<paperId>]]  -- direct DAG citation
  ##   [[cite:<doi>]]          -- looked up in the genesis registry
  ##   [[cite:<bibkey>]]       -- looked up by title match in committed papers
  for key in citeKeys:
    if key.toLowerAscii().startsWith("dag:"):
      let pid = key[4 ..^ 1].strip
      if l.isCommitted(pid):
        result.add Citation(paperId: pid)
    elif l.genesisDoi.hasKey(key.toLowerAscii):
      result.add Citation(paperId: l.genesisDoi[key.toLowerAscii], doi: key)
    else:
      # try title match against committed papers
      for pid, p in l.papers:
        if p.title.toLowerAscii() == key.toLowerAscii():
          result.add Citation(paperId: pid)
          break

proc manuscriptText*(text: string): string =
  ## The text a content hash covers: the buffer without its #+DAG_ID: line,
  ## which is added on commit.
  text.splitLines().filterIt(not it.toLowerAscii().startsWith("#+dag_id:")).join("\n")

proc bufferPaper(a: App): tuple[paper: Paper; err: string] =
  ## The paper the current buffer would submit as: title, authors resolved to
  ## their declared keys, citations, and the content hash of the text. The
  ## same buffer gives the same id on every co-author's machine.
  let text = a.ed.fullText()
  let (title, authors, citeKeys) = a.extractPaper()
  if title.len == 0: return (Paper(), "no #+TITLE: header")
  if authors.len == 0: return (Paper(), "no #+AUTHOR: header")
  let citations = ledger.resolveCitations(citeKeys)
  if citations.len == 0:
    return (Paper(), "no citable references found (" & $citeKeys.len &
                     " cite keys, 0 resolvable -- dag-import first?)")
  (makePaper(title, ledger.resolveAuthors(authors), citations,
             content = contentHash(manuscriptText(text))), "")

proc reviewCopy(a: App): string =
  ## The Word copy reviewers get: the #+OTD_DOCX: target, or the .docx next
  ## to the .org (what otd-export writes); "" if there is none.
  let path = a.ed.fullText().orgHeader("OTD_DOCX")
  if path.len > 0: return expandTilde(path)
  if a.filePath.len > 0: return a.filePath.changeFileExt("docx")

proc freshReviewCopy(a: App): tuple[path, err: string] =
  ## The Word copy, if it exists and is not older than the saved manuscript.
  let docx = a.reviewCopy()
  if docx.len == 0 or not fileExists(docx):
    return ("", "no Word copy -- otd-export first")
  if a.filePath.len > 0 and fileExists(a.filePath) and
     getLastModificationTime(docx) < getLastModificationTime(a.filePath):
    return ("", "the Word copy is older than the manuscript -- save and otd-export first")
  (docx, "")

proc attachReviewCopy(a: App; p: var Paper): string =
  ## With archives configured, upload the Word copy and point the paper at
  ## it; "" on success, else why not. Without archives there is nothing to do.
  let archives = loadArchives()
  if archives.len == 0: return ""
  let (docx, err) = a.freshReviewCopy()
  if err.len > 0: return err
  try:
    p.blob = storeFile(archives, docx).address   # plain: candidates fetch it
  except FileError, IOError, OSError:
    return "could not store the Word copy: " & getCurrentExceptionMsg()

proc submitBuffer(a: var App): tuple[paper: Paper; err: string; note: string] =
  ## Submit the current buffer; the error names any missing sign-offs.
  if not dagReady: return (Paper(), "no ledger (wkbenchless ctl dag-init first)", "")
  var (p, err) = a.bufferPaper()
  if err.len == 0: err = a.attachReviewCopy(p)
  result.paper = p
  result.err = err
  if err.len > 0: return
  try:
    ledger.submit(p)
    result.note = publish(paperRecord(p))   # to the reviewers and the archives
  except LedgerError as e:
    result.err = e.msg

proc preprintBuffer(a: var App): tuple[paper: Paper; err: string; note: string] =
  ## Post the current buffer as a preprint (no review); the error names any
  ## missing sign-offs.
  if not dagReady: return (Paper(), "no ledger (wkbenchless ctl dag-init first)", "")
  var (p, err) = a.bufferPaper()
  if err.len == 0: err = a.attachReviewCopy(p)
  result.paper = p
  result.err = err
  if err.len > 0: return
  try:
    ledger.postPreprint(p)
    result.note = publish(preprintRecord(p))
  except LedgerError as e:
    result.err = e.msg

# -- co-author rounds ----------------------------------------------------------
# Each request-review is a round: which file, which version, sent to whom.
# Kept in <data dir>/wkb-dag/rounds.json so replies find their manuscript.

type Round = object
  file, id, paperId: string
  round: int
  sentTo: seq[string]

proc roundsPath(): string = getDataDir() / "wkb-dag" / "rounds.json"

proc loadRounds(): seq[Round] =
  if fileExists(roundsPath()):
    try:
      for r in parseFile(roundsPath()):
        result.add Round(file: r["file"].getStr, id: r["id"].getStr,
                         paperId: r["paperId"].getStr, round: r["round"].getInt,
                         sentTo: r["sentTo"].getElems.mapIt(it.getStr))
    except CatchableError:
      discard

proc saveRounds(rounds: seq[Round]) =
  createDir(roundsPath().parentDir)
  var j = newJArray()
  for r in rounds:
    j.add %*{"file": r.file, "id": r.id, "paperId": r.paperId, "round": r.round,
             "sentTo": r.sentTo}
  writeFile(roundsPath(), $j)

proc mailInbox(): string = getDataDir() / "wkb-dag" / "inbox"

# -- ctl verbs ------------------------------------------------------------------
proc extend*(app: var App) =
  registerCollabHandler("dag-paper", onDagPaper)
  registerCollabHandler("dag-review", onDagReview)
  registerCollabHandler("dag-declaration", onDagDeclaration)
  registerCollabHandler("dag-signoff", onDagSignoff)
  registerCollabHandler("dag-extend", onDagExtend)
  registerCollabHandler("dag-sync-request", onDagSyncRequest)
  registerCollabHandler("dag-ledger", onDagLedger)
  onPeerJoined(proc(a: var App; send: CollabSend) =
    if dagReady:                      # a new guest gets the ledger and the queue
      send(ledgerJson(ledger))
      for reg in ledger.pending: send(paperRecord(reg.paper, reg.extensions)))
  onCollabStatus(dagStatus)
  registerCtlVerb("dag-identity", "create or show your signing key: [orcid]",
    proc(a: var App; args: seq[string]; body: string): string =
      if args.len >= 1:
        if loadMyIdentity():
          if myIdentity.orcid != args[0]:
            return "dag: you already have a key for " & myIdentity.orcid &
                   " (" & defaultIdentityPath() & "); remove it to start over"
        else:
          try:
            myIdentity = newIdentity(args[0])
            myIdentity.saveIdentity(defaultIdentityPath())
            haveIdentity = true
          except IdentityError as e:
            return "dag: " & e.msg
      if not loadMyIdentity():
        return "dag: no key yet -- dag-identity <your ORCID iD>"
      result = "dag: " & myIdentity.orcid & "  " & myIdentity.keyId
      let declared = ledger.declarations.getOrDefault(myIdentity.keyId)
      if dagReady and (declared.orcid != myIdentity.orcid or
                       declared.ring != myIdentity.ringKeyId):
        try:
          result.add "\n" & declareMine()
        except LedgerError as e:
          result.add "\ndeclaration refused: " & e.msg
      a.msg = result.splitLines()[0])

  registerCtlVerb("dag-init",
    "create a ledger: <supply> <id1,id2,...|me> [--signed] [--rule] [--draw=K/min]",
    proc(a: var App; args: seq[string]; body: string): string =
      if args.len < 2:
        return "usage: dag-init <supply> <id1,id2,...> [--signed] [--rule] [--draw=K/min]"
      let supply = try: parseInt(args[0]) except: 1000
      var ids = args[1].split(",").mapIt(it.strip)
      if "me" in ids:
        if not loadMyIdentity():
          return "dag: 'me' needs a key -- dag-identity <your ORCID iD> first"
        ids = ids.mapIt(if it == "me": myIdentity.keyId else: it)
      var funders: seq[string]
      var allocation, fquorum = 0
      for arg in args:
        try:
          if arg.startsWith("--funders="):
            funders = arg[10 .. ^1].split(",").mapIt(it.strip)
            if "me" in funders:
              if not loadMyIdentity(): return "dag: 'me' needs a key -- dag-identity first"
              funders = funders.mapIt(if it == "me": myIdentity.keyId else: it)
          elif arg.startsWith("--allocation="): allocation = parseInt(arg[13 .. ^1])
          elif arg.startsWith("--fquorum="): fquorum = parseInt(arg[10 .. ^1])
        except ValueError:
          return "dag: --allocation and --fquorum take whole numbers"
      ledger = newLedger(supply, ids, funders, allocation, fquorum)
      for arg in args:
        if arg.startsWith("--council="):
          let c = arg[10 .. ^1].split("/")
          try:
            if c.len != 4: raise newException(ValueError, "")
            ledger.councilSeats = parseInt(c[0])
            ledger.councilQuorum = parseInt(c[1])
            ledger.councilYears = parseInt(c[2])
            ledger.councilFrom = parseInt(c[3])
          except ValueError:
            return "dag: --council=seats/quorum/years/papers, e.g. --council=25/9/10/500"
      ledger.requireSignatures = "--signed" in args
      ledger.byRule = "--rule" in args
      for arg in args:
        if arg.startsWith("--draw="):
          let parts = arg[7 .. ^1].split("/")
          try:
            ledger.drawSize = parseInt(parts[0])
            if parts.len > 1: ledger.drawMin = parseInt(parts[1])
          except ValueError:
            return "dag: --draw=K/min takes two numbers, e.g. --draw=9/6"
      dagReady = true
      var note = toArchives(genesisRecord(ledger))
      if loadMyIdentity():
        try: discard declareMine() except LedgerError: discard
      a.msg = "dag: ledger created, supply=" & $supply & ", " & $ids.len &
              " members" & (if ledger.requireSignatures: ", signed" else: "") &
              (if ledger.byRule: ", reviewers by rule (K=" & $ledger.drawSize &
                                 ", min " & $ledger.drawMin & ")" else: "") &
              (if funders.len > 0: ", treasury " & $allocation & " coins held by " &
                 $funders.len & " funder key(s), quorum " & $ledger.funderQuorum else: "") &
              note
      a.msg)

  registerCtlVerb("dag-import", "import a paper by DOI: <doi> <title>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger (run dag-init first)"
      if args.len < 2: return "usage: dag-import <doi> <title>"
      let authors = if body.len > 0: body.splitLines().filterIt(it.len > 0) else: @["imported"]
      let title = args[1 .. ^1].join(" ")
      if ledger.genesisDoi.hasKey(args[0].toLowerAscii): return "dag: already imported: " & args[0]
      ledger.importPaper(args[0], title, authors)
      a.msg = "dag: imported '" & title & "' (DOI: " & args[0] & ")" &
              toArchives(importRecord(args[0], title, authors))
      a.msg)

  registerCtlVerb("dag-signoff", "sign off the current buffer as its co-author",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger (run dag-init first)"
      if not loadMyIdentity():
        return "dag: signing off needs a key -- dag-identity <your ORCID iD>"
      let (p, err) = a.bufferPaper()
      if err.len > 0: return "dag: " & err
      if myIdentity.keyId notin p.authors:
        return "dag: you are not among the authors (#+AUTHOR: needs your " &
               "ORCID iD, " & myIdentity.orcid & ")"
      try:
        let s = myIdentity.signSignoff(p.id)
        ledger.recordSignoff(s)
        let note = publish(signoffRecord(s))
        let missing = ledger.missingSignoffs(p)
        a.msg = "dag: signed off " & p.id[0 ..< 8] &
                (if missing.len == 0: " -- all authors signed, ready to submit"
                 else: " -- " & $missing.len & " author(s) still to sign") & note
        result = a.msg
      except LedgerError as e:
        result = "dag: " & e.msg)

  registerCtlVerb("dag-submit", "submit the current org buffer as a paper",
    proc(a: var App; args: seq[string]; body: string): string =
      let (p, err, note) = a.submitBuffer()
      if err.len > 0: return "dag: " & err
      a.msg = "dag: submitted '" & p.title & "' (" & $p.citations.len &
              " citations) -- id=" & p.id[0 ..< 8] & note &
              " -- awaiting " & $minReviewers & " reviews"
      p.id)

  registerCtlVerb("dag-preprint", "post the current org buffer as a preprint (no review)",
    proc(a: var App; args: seq[string]; body: string): string =
      let (p, err, note) = a.preprintBuffer()
      if err.len > 0: return "dag: " & err
      a.msg = "dag: preprint '" & p.title & "' posted -- id=" & p.id[0 ..< 8] & note &
              " -- not peer reviewed; dag-submit later for review"
      p.id)

  registerCtlVerb("dag-review", "review: <paperId> <accept|reject|sendback|abstain>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 2:
        return "usage: dag-review <paperId> <accept|reject|sendback|abstain>"
      var pid = args[0]
      let verdict = case args[1].toLowerAscii()
        of "accept": rvAccept
        of "reject": rvReject
        of "sendback": rvSendBack
        of "abstain": rvAbstain
        else: rvAccept
      if args.len >= 3:
        return "dag: the reviewer is your key now; no reviewer argument"
      # signed with this machine's key; without one, the old unsigned path
      # (git user.name), which a --signed ledger refuses
      if not loadMyIdentity() and ledger.requireSignatures:
        return "dag: this ledger needs signed reviews -- dag-identity <your ORCID iD>"
      var reviewer = if haveIdentity: myIdentity.keyId else: gitUserName()
      if reviewer.len == 0: reviewer = "anonymous"
      # accept a prefix: expand short IDs against pending papers
      if pid.len < 40:
        for reg in ledger.pending:
          if reg.paper.id.startsWith(pid):
            pid = reg.paper.id; break
      try:
        # drawn by rule: anonymous, ring-signed over the candidates
        let review =
          if ledger.byRule and haveIdentity:
            ledger.signRingReview(myIdentity, pid, verdict)
          elif haveIdentity: myIdentity.signReview(pid, verdict)
          else: Review(paperId: pid, reviewerId: reviewer, verdict: verdict)
        ledger.addReview(pid, review)
        # broadcast the review to collab peers
        let note = publish(reviewRecord(review))
        # check if ready to commit
        for i in 0 ..< ledger.pending.len:
          if ledger.pending[i].paper.id == pid:
            if ledger.readyToCommit(ledger.pending[i]):
              var reg = ledger.pending[i]
              ledger.commit(reg)
              a.msg = "dag: committed '" & reg.paper.title & "'" & note
              # inject the #+DAG_ID: header into the org file
              let text = a.ed.fullText()
              if text.orgHeader("DAG_ID").len == 0:
                a.ed.gotoPos(0)
                a.ed.insertText("#+DAG_ID: " & reg.paper.id & "\n")
              result = "committed"
            elif verdict == rvSendBack:
              a.msg = "dag: sent back for amendments" & note
              result = a.msg
            else:
              a.msg = "dag: review recorded (" & $ledger.pending[i].acceptCount &
                      "/" & $minReviewers & " accepts)" & note
              result = a.msg
            return
        result = "dag: review recorded" & note
      except LedgerError as e:
        result = "dag: " & e.msg)

  registerCtlVerb("dag-status", "ledger summary",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      var lines: seq[string]
      lines.add "papers: " & $ledger.papers.len
      lines.add "pending: " & $ledger.pending.len
      lines.add "supply: " & formatCoins(ledger.supply)
      lines.add "balances:"
      for id, bal in ledger.balances:
        lines.add "  " & id & ": " & formatCoins(bal)
      lines.join("\n"))

  registerCtlVerb("dag-pending", "list pending registrations",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if ledger.pending.len == 0: return "dag: no pending papers"
      var lines: seq[string]
      for reg in ledger.pending:
        var line = reg.paper.id[0 ..< 8] & "  '" & reg.paper.title &
                   "'  (" & $reg.acceptCount & "/" & $minReviewers & " accepts"
        if ledger.byRule:
          line.add(if reg.candidates.len == 0: ", waiting for reviewer pool"
                   else: ", " & $reg.candidates.len & " candidates")
          if myKeyId().len > 0 and myKeyId() in reg.candidates:
            line.add ", you are one"
        lines.add line & ")"
      lines.join("\n"))

  proc findPending(prefix: string): int =
    for i, reg in ledger.pending:
      if reg.paper.id.startsWith(prefix): return i
    -1

  registerCtlVerb("dag-candidates", "candidate set of a pending paper: <paperId>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 1: return "usage: dag-candidates <paperId>"
      let i = findPending(args[0])
      if i < 0: return "dag: no pending paper " & args[0]
      let reg = ledger.pending[i]
      if not ledger.byRule: return "dag: this ledger takes volunteer reviewers"
      if reg.candidates.len == 0:
        return "dag: waiting -- " & $ledger.drawOrder(reg.paper, reg.seed,
               ledger.order.len).len & " eligible after conflicts, " &
               $ledger.drawMin & " needed"
      var lines = @["'" & reg.paper.title & "' -- " & $reg.candidates.len &
                    " candidates at height " & $reg.height &
                    (if reg.extensions > 0: ", " & $reg.extensions & " extension(s)" else: "") &
                    (if ledger.verifyDraw(reg): ", draw verified" else: ", DRAW DOES NOT VERIFY")]
      for c in reg.candidates:
        let orcid = ledger.orcidOf(c)
        let ringless = ledger.declarations.getOrDefault(c).ring.len == 0
        lines.add "  " & (if c.len > 28: c[0 ..< 28] & "…" else: c) &
                  (if orcid.len > 0: "  " & orcid else: "") &
                  (if ringless: "  (no ring key: cannot review anonymously)" else: "") &
                  (if c == myKeyId(): "  (you)" else: "")
      lines.join("\n"))

  registerCtlVerb("dag-extend", "draw K more reviewer candidates: <paperId>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 1: return "usage: dag-extend <paperId>"
      let i = findPending(args[0])
      if i < 0: return "dag: no pending paper " & args[0]
      let pid = ledger.pending[i].paper.id
      try:
        ledger.extendDraw(pid)
        a.msg = "dag: " & $ledger.pending[i].candidates.len & " candidates for " &
                pid[0 ..< 8] & publish(extendRecord(pid))
        a.msg
      except LedgerError as e:
        "dag: " & e.msg)

  registerCtlVerb("dag-citedby", "who cites this paper: <paperId>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 1: return "usage: dag-citedby <paperId>"
      let cites = ledger.citedBy(args[0])
      if cites.len == 0: return "dag: nobody cites this"
      var lines: seq[string]
      for c in cites:
        let p = ledger.papers[c]
        lines.add p.id[0 ..< 8] & "  '" & p.title & "'"
      lines.join("\n"))

  registerCtlVerb("dag-bib", "generate BibTeX for a paper: <paperId>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 1: return "usage: dag-bib <paperId>"
      if not ledger.isCommitted(args[0]): return "dag: paper not found"
      let p = ledger.papers[args[0]]
      let e = ledger.bibEntryFor(p)
      result = e.toBib())

  registerCtlVerb("dag-suggest", "suggest reviewers for a pending paper: <paperId>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 1: return "usage: dag-suggest <paperId>"
      var pid = args[0]
      if pid.len < 40:
        for reg in ledger.pending:
          if reg.paper.id.startsWith(pid):
            pid = reg.paper.id; break
      for reg in ledger.pending:
        if reg.paper.id == pid:
          let suggestions = ledger.suggestReviewers(reg.paper)
          if suggestions.len == 0: return "dag: no reviewers found in field"
          var lines: seq[string]
          for s in suggestions:
            lines.add s.id & "  (score: " & $s.score & ")"
          return lines.join("\n")
      return "dag: paper not pending")

  registerCtlVerb("dag-blind", "show the blind review copy of a pending paper",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 1: return "usage: dag-blind <paperId>"
      var pid = args[0]
      if pid.len < 40:
        for reg in ledger.pending:
          if reg.paper.id.startsWith(pid):
            pid = reg.paper.id; break
      for reg in ledger.pending:
        if reg.paper.id == pid:
          return "dag: blind copy is " & $blindCopy(a.ed.fullText()).len &
                 " chars (original: " & $a.ed.fullText().len & ")"
      return "dag: paper not pending")

  registerCtlVerb("dag-faucet", "bootstrap a new identity: <toId>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 1: return "usage: dag-faucet <toId>"
      try:
        # on a signed ledger the faucet is claimed by the key itself, once
        # per ORCID iD: `me` signs this machine's claim
        let mine = args[0] == "me" or (loadMyIdentity() and args[0] == myIdentity.keyId)
        let record = if mine and loadMyIdentity(): faucetClaim(myIdentity)
                     else: faucetRecord(args[0])
        let to = record["to"].getStr
        ledger.faucet(to, record{"signature"}.getStr)
        a.msg = "dag: faucet gave " & formatCoins(faucetAmount) & " coins to " & to &
                toArchives(record)
        result = a.msg
      except LedgerError as e:
        result = "dag: " & e.msg)

  registerCtlVerb("dag-withdraw", "take your paper out of review: <paperId>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 1: return "usage: dag-withdraw <paperId>"
      if not loadMyIdentity(): return "dag: withdrawing needs your key (dag-identity)"
      let record = withdrawRecord(myIdentity, args[0])
      try:
        a.msg = "dag: " & ledger.applyRecord(record, false) & toArchives(record)
        result = a.msg
      except LedgerError as e:
        result = "dag: " & e.msg)

  registerCtlVerb("dag-stand", "stand for the treasury council: <term>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if not loadMyIdentity(): return "dag: standing needs your key (dag-identity)"
      let term = try: parseInt(args[0]) except: ledger.termOf(ledger.now) + 1
      let record = standRecord(myIdentity, term)
      try:
        a.msg = "dag: " & ledger.applyRecord(record, false) & toArchives(record)
        result = a.msg
      except LedgerError as e:
        result = "dag: " & e.msg)

  registerCtlVerb("dag-treasury",
    "treasury spends: sign <to> <amount> | send <to> <amount> <key:sig>...",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 3: return "usage: dag-treasury sign <to> <amount> | send <to> <amount> <key:sig>..."
      let amount = try: int(parseFloat(args[2]) * coinUnit.float + 0.5) except: 0
      let next = ledger.transferSeq.getOrDefault(treasuryId) + 1
      let (signers, quorum, council) = ledger.treasurySigners()
      case args[0]
      of "sign":
        if not loadMyIdentity(): return "dag: signing needs your key (dag-identity)"
        if myIdentity.keyId notin signers:
          return "dag: your key is not among the treasury's signers"
        a.msg = "dag: treasury transfer #" & $next & " of " & formatCoins(amount) &
                " to " & args[1] & " -- your signature (send it to whoever collects; " &
                $quorum & " of the " & (if council: "council" else: "funders") & " needed): " &
                myIdentity.keyId & ":" &
                myIdentity.signTransfer(treasuryId, args[1], amount, next)
        result = a.msg
      of "send":
        var sigs: seq[(string, string)]
        for x in args[3 .. ^1]:
          let i = x.find(':')
          if i > 0: sigs.add (x[0 ..< i], x[i + 1 .. ^1])
        let record = transferRecord(treasuryId, args[1], amount, next, sigs)
        try:
          a.msg = "dag: " & ledger.applyRecord(record, false) & toArchives(record)
          result = a.msg
        except LedgerError as e:
          result = "dag: " & e.msg
      else:
        result = "usage: dag-treasury sign <to> <amount> | send <to> <amount> <key:sig>...")

  registerCtlVerb("dag-transfer", "move coins: <from|me> <to> <amount>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 3: return "usage: dag-transfer <from|me> <to> <amount>"
      # in coins, decimals allowed; the ledger counts micro-coins
      let amount = try: int(parseFloat(args[2]) * coinUnit.float + 0.5) except: 0
      let mine = args[0] == "me" or (loadMyIdentity() and args[0] == myIdentity.keyId)
      if ledger.requireSignatures or mine:
        # a ledger record, signed by our own key
        if not mine or not loadMyIdentity():
          return "dag: on a signed ledger you transfer only your own coins (from = me)"
        let next = ledger.transferSeq.getOrDefault(myIdentity.keyId) + 1
        let record = transferRecord(myIdentity.keyId, args[1], amount, next,
          [(myIdentity.keyId, myIdentity.signTransfer(myIdentity.keyId, args[1], amount, next))])
        try:
          a.msg = "dag: " & ledger.applyRecord(record, false) & toArchives(record)
          return a.msg
        except LedgerError as e:
          return "dag: " & e.msg
      try:
        ledger.transfer(args[0], args[1], amount)
        a.msg = "dag: transferred " & formatCoins(amount) & " coins from " & args[0] &
                " to " & args[1]
        result = a.msg
      except LedgerError as e:
        result = "dag: " & e.msg)

  registerCtlVerb("dag-sync", "request the full ledger from the collab host",
    proc(a: var App; args: seq[string]; body: string): string =
      if not collabConnected(): return "dag: not in a collab session (tox-join first)"
      collabBroadcast(%*{"t": "dag-sync-request"})
      "dag: asked the host for its ledger")

  registerCtlVerb("dag-archives", "archive peers: [add <url> | remove <url>]",
    proc(a: var App; args: seq[string]; body: string): string =
      var urls = loadArchives()
      if args.len >= 2:
        let url = args[1].strip(leading = false, chars = {'/'})
        case args[0]
        of "add":
          if url notin urls: urls.add url
        of "remove":
          urls.keepItIf(it != url)
        else:
          return "usage: dag-archives [add <url> | remove <url>]"
        saveArchives(urls)
      if urls.len == 0: return "dag: no archives (dag-archives add <url>)"
      var lines: seq[string]
      for url in urls:
        try:
          let st = state(url)
          lines.add url & "  height " & $st.height & "  root " &
                    (if st.root.len > 12: st.root[0 ..< 12] else: "(empty)")
        except ArchiveError as e:
          lines.add url & "  unreachable: " & e.msg
      lines.join("\n"))

  registerCtlVerb("request-review",
    "send this version to the co-authors: [--due=YYYY-MM-DD]",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger (dag-pull or dag-init first)"
      if not loadMyIdentity():
        return "dag: requests are signed -- dag-identity <your ORCID iD> first"
      let archives = loadArchives()
      if archives.len == 0: return "dag: no archives (dag-archives add <url>)"
      if a.filePath.len == 0: return "dag: save the manuscript first"
      let (p, err) = a.bufferPaper()
      if err.len > 0: return "dag: " & err
      if myIdentity.keyId notin p.authors:
        return "dag: you are not among the authors (#+AUTHOR: needs your ORCID iD)"
      let coauthors = p.authors.filterIt(it != myIdentity.keyId)
      let keyed = coauthors.filterIt(it.isKeyId)
      let keyless = coauthors.filterIt(not it.isKeyId)
      if keyed.len == 0:
        return "dag: no co-author with a declared key (#+AUTHOR: Name (ORCID iD), " &
               "and each runs dag-identity or Cartouche once)"
      let (docx, docxErr) = a.freshReviewCopy()
      if docxErr.len > 0: return "dag: " & docxErr
      var due = ""
      for arg in args:
        if arg.startsWith("--due="): due = arg[6 .. ^1]
      var rounds = loadRounds()
      let round = 1 + rounds.countIt(it.file == a.filePath)
      # the Word copy goes to the archives once, encrypted with this round's
      # key; each sealed request carries the address and the key
      let fileKey = newFileKey()
      let stored =
        try: storeFile(archives, docx, fileKey)
        except FileError, IOError, OSError:
          return "dag: could not store the Word copy: " & getCurrentExceptionMsg()
      let m = CoauthorMessage(kind: mkRequest, orcid: myIdentity.orcid,
                              name: gitUserName(), id: requestId(p.id, round),
                              paperId: p.id, title: p.title, round: round, due: due,
                              docxRef: stored.address, docxKey: fileKey,
                              org: a.ed.fullText())
      var sent, failed: seq[string]
      for k in keyed:
        try:
          discard sendMessage(archives, myIdentity, k, m)
          sent.add k
        except ArchiveError as e:
          failed.add (let o = ledger.orcidOf(k); if o.len > 0: o else: k) & " (" & e.msg & ")"
      if sent.len > 0:
        rounds.add Round(file: a.filePath, id: m.id, paperId: p.id, round: round,
                         sentTo: sent)
        saveRounds(rounds)
      a.msg = "dag: round " & $round & " sent to " & $sent.len & " co-author(s)" &
              (if failed.len > 0: "; not sent: " & failed.join(", ") else: "") &
              (if keyless.len > 0: "; no key (send another way): " & keyless.join(", ")
               else: "")
      a.msg)

  registerCtlVerb("dag-mail", "collect co-author requests and replies",
    proc(a: var App; args: seq[string]; body: string): string =
      if not loadMyIdentity(): return "dag: no key -- dag-identity <your ORCID iD>"
      let archives = loadArchives()
      if archives.len == 0: return "dag: no archives (dag-archives add <url>)"
      let (items, junk, problems) = collectMessages(archives, myIdentity)
      let rounds = loadRounds()
      var lines: seq[string]
      deleteMessages(myIdentity, junk)
      for item in items:
        let m = item.message
        let who = (if m.name.len > 0: m.name & " " else: "") &
                  (if m.orcid.len > 0: "(" & m.orcid & ")" else: m.sender[0 ..< 20])
        try:
          case m.kind
          of mkReply:
            var found = -1
            for i, r in rounds:
              if r.id == m.id: found = i
            if found < 0:
              # left on the archives: another of our machines may know it
              lines.add "reply from " & who & " to a request not sent from here " &
                        m.id[0 ..< 8] & " (left in the mailbox)"
              continue
            let r = rounds[found]
            if m.sender notin r.sentTo:
              deleteMessages(myIdentity, item.refs)
              lines.add "dropped a reply from " & who & ": not sent to them"
              continue
            let tag = if m.orcid.len > 0: m.orcid else: m.sender[8 ..< 16]
            let base = r.file.parentDir / r.file.splitFile.name & ".r" & $r.round & "." & tag
            var saved: seq[string]
            if m.docxRef.len > 0:
              fetchFile(archives, m.docxRef, base & ".docx", m.docxKey)
              saved.add base.extractFilename & ".docx"
            if m.org.len > 0:
              writeFile(base & ".org", m.org); saved.add base.extractFilename & ".org"
            deleteMessages(myIdentity, item.refs)
            lines.add "round " & $r.round & " reply from " & who &
                      (if m.signoff: ", SIGNED OFF" else: ", comments") &
                      (if saved.len > 0: " -> " & saved.join(", ") else: "")
          of mkRequest:
            createDir(mailInbox())
            let base = mailInbox() / m.id
            writeFile(base & ".org", "#+REVIEW_REQUEST: " & m.id & " " & m.sender &
                                     "\n" & m.org)
            if m.docxRef.len > 0:
              fetchFile(archives, m.docxRef, base & ".docx", m.docxKey)
            deleteMessages(myIdentity, item.refs)
            lines.add "review request from " & who & ": '" & m.title & "', round " &
                      $m.round & (if m.due.len > 0: ", due " & m.due else: "") &
                      " -> " & base & ".org"
        except IOError, OSError, FileError:
          lines.add "could not save a message from " & who & ": " & getCurrentExceptionMsg()
      lines.add problems
      if lines.len == 0: return "dag: no mail"
      a.msg = "dag: " & $items.len & " message(s)"
      lines.join("\n"))

  registerCtlVerb("review-reply", "send this request copy back: [--signoff]",
    proc(a: var App; args: seq[string]; body: string): string =
      if not loadMyIdentity(): return "dag: no key -- dag-identity <your ORCID iD>"
      let archives = loadArchives()
      if archives.len == 0: return "dag: no archives (dag-archives add <url>)"
      let text = a.ed.fullText()
      let header = text.orgHeader("REVIEW_REQUEST").splitWhitespace()
      if header.len < 2:
        return "dag: not a review request copy (no #+REVIEW_REQUEST: line; dag-mail saves them)"
      let (id, replyTo) = (header[0], header[1])
      let cut = id.rfind("-r")
      if cut <= 0: return "dag: bad request id " & id
      let paperId = id[0 ..< cut]
      let round = try: parseInt(id[cut + 2 .. ^1]) except ValueError: 0
      let org = text.splitLines().filterIt(
        not it.toLowerAscii().startsWith("#+review_request:")).join("\n")
      let signoff = "--signoff" in args
      var note = ""
      if signoff:
        let s = myIdentity.signSignoff(paperId)
        if dagReady:
          try: ledger.recordSignoff(s) except LedgerError: discard
          collabBroadcast(signoffRecord(s))
        note = toArchives(signoffRecord(s))
      let m = CoauthorMessage(kind: mkReply, orcid: myIdentity.orcid,
                              name: gitUserName(), id: id, paperId: paperId,
                              round: round, signoff: signoff, org: org)
      try:
        discard sendMessage(archives, myIdentity, replyTo, m)
      except ArchiveError as e:
        return "dag: reply not sent: " & e.msg
      a.msg = "dag: reply sent" & (if signoff: ", signed off " & paperId[0 ..< 8] else: "") & note
      a.msg)

  registerCtlVerb("dag-attach", "store a data file on the archives: <file> [--encrypt]",
    proc(a: var App; args: seq[string]; body: string): string =
      let archives = loadArchives()
      if archives.len == 0: return "dag: no archives (dag-archives add <url>)"
      let files = args.filterIt(not it.startsWith("--"))
      if files.len < 1: return "usage: dag-attach <file> [--encrypt]"
      let path = expandTilde(files[0])
      if not fileExists(path): return "dag: no such file: " & path
      let key = if "--encrypt" in args: newFileKey() else: ""
      try:
        let f = storeFile(archives, path, key)
        a.msg = "dag: stored " & path.extractFilename & " (" & $(f.size div 1024) &
                " KB) as " & filePrefix & f.address
        result = filePrefix & f.address &
                 (if key.len > 0: "\nkey " & key & "  (share it only with who may read the file)"
                  else: "") &
                 "\non " & f.archives.join(", ")
      except FileError, IOError, OSError:
        result = "dag: " & getCurrentExceptionMsg())

  registerCtlVerb("dag-fetch", "fetch a stored file: <wkb:address> <dest> [key]",
    proc(a: var App; args: seq[string]; body: string): string =
      let archives = loadArchives()
      if archives.len == 0: return "dag: no archives (dag-archives add <url>)"
      if args.len < 2: return "usage: dag-fetch <wkb:address> <dest> [key]"
      let address = parseCitation(args[0])
      if address.len == 0: return "dag: not a file address: " & args[0]
      let dest = expandTilde(args[1])
      try:
        fetchFile(archives, address, dest, if args.len >= 3: args[2] else: "")
        a.msg = "dag: fetched " & dest
        a.msg
      except FileError, IOError, OSError:
        "dag: " & getCurrentExceptionMsg())

  registerCtlVerb("dag-pull", "replace the ledger with an archive's (replayed here)",
    proc(a: var App; args: seq[string]; body: string): string =
      let urls = loadArchives()
      if urls.len == 0: return "dag: no archives (dag-archives add <url>)"
      var errors: seq[string]
      for url in urls:
        try:
          let (l, height, root) = pullLedger(url)
          ledger = l
          dagReady = true
          # do the other archives agree?
          var disagree: seq[string]
          for other in urls:
            if other == url: continue
            try:
              let st = state(other)
              if st.height == height and st.root != root: disagree.add other
            except ArchiveError: discard
          a.msg = "dag: pulled " & $height & " records from " & url & " (" &
                  $ledger.papers.len & " papers, " & $ledger.pending.len & " pending)" &
                  (if disagree.len > 0: " -- DISAGREES with " & disagree.join(", ")
                   else: "")
          return a.msg
        except ArchiveError as e:
          errors.add e.msg
      "dag: no archive could be pulled: " & errors.join("; "))

  # commands for interactive use
  defcommand("dag-submit", "Submit this buffer as a paper to the DAG",
             proc(a: var App) =
    ## Submit this org file as a paper to the citation ledger: its title,
    ## authors and [[cite:]] citations. Says which sign-offs are missing,
    ## if any.
    let (p, err, note) = a.submitBuffer()
    a.msg =
      if err.len > 0: "dag: " & err
      else: "dag: submitted '" & p.title & "' -- " & note &
            $p.citations.len & " citations, id=" & p.id[0 ..< 8])
  defcommand("dag-status", "Show the DAG ledger status",
             proc(a: var App) =
    ## Show how many papers the ledger holds, and how many are pending.
    a.msg = "dag: " & $ledger.papers.len & " papers, " &
            $ledger.pending.len & " pending")
