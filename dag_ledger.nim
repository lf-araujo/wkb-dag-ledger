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
##   dag-init <supply> <id1,id2,...> [--signed]
##                                     -- create a ledger with founding members
##                                        ("me" = your key); --signed requires
##                                        signed reviews
##   dag-import <doi> <title>          -- import a traditional paper by DOI
##   dag-submit                       -- submit the current org buffer as a paper
##   dag-review <paperId> <accept|reject|sendback|abstain>
##                                     -- review a pending paper, signed with your
##                                        key (without one: git user.name, unsigned)
##   dag-status                        -- ledger summary
##   dag-pending                       -- list pending registrations
##   dag-citedby <paperId>             -- who cites this paper
##   dag-bib <paperId>                 -- generate the BibTeX entry
##   dag-sync                          -- request the full ledger from the host
##
## Review channel: DAG messages travel over the collab session as their own
## message kinds (dag-paper, dag-review, dag-declaration, dag-sync-request,
## dag-ledger),
## registered with tox_collab's channel API, which knows nothing about them.
## The host relays papers and reviews to the other guests.

import wkbcore
import wkbdag
import wkbbib
import tox_collab           # requires the collab package: the review channel
import std/[os, strutils, tables, json, sequtils, times]

var ledger*: Ledger
var dagReady* = false

# -- wire format -----------------------------------------------------------------
proc paperJson(p: Paper): JsonNode =
  %*{"t": "dag-paper", "id": p.id, "title": p.title, "authors": p.authors,
     "citations": p.citations.mapIt(%*{"paperId": it.paperId, "doi": it.doi})}

proc ledgerJson(l: Ledger): JsonNode =
  var papers = newJArray()
  for pid, p in l.papers:
    papers.add %*{"id": p.id, "title": p.title, "authors": p.authors, "fee": p.fee,
                  "citations": p.citations.mapIt(%*{"paperId": it.paperId, "doi": it.doi})}
  var balances = newJObject()
  for id, bal in l.balances: balances[id] = newJInt(bal)
  var genesis = newJObject()
  for doi, pid in l.genesisDoi: genesis[doi] = newJString(pid)
  var edges = newJArray()
  for e in l.edges:
    edges.add %*{"kind": $e.kind, "target": e.target, "issuers": e.issuers,
                 "reason": e.reason, "replacement": e.replacement}
  %*{"t": "dag-ledger", "papers": papers, "balances": balances, "genesis": genesis,
     "order": l.order.mapIt(newJString(it)), "founders": l.founders,
     "edges": edges, "requireSignatures": l.requireSignatures,
     "declarations": toSeq(l.declarations.values).mapIt(
       %*{"orcid": it.orcid, "key": it.key, "issued": it.issued, "sig": it.sig})}

proc citationsOf(j: JsonNode): seq[Citation] =
  for c in j["citations"]:
    result.add Citation(paperId: c["paperId"].getStr(), doi: c["doi"].getStr())

proc onDagPaper(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## A paper submitted for review: relay it (host), add it to our pending list.
  relay(j)
  try:
    let p = Paper(id: j["id"].getStr(), title: j["title"].getStr(),
                  authors: j["authors"].mapIt(it.getStr()),
                  citations: citationsOf(j), fee: defaultFee)
    if not ledger.isCommitted(p.id) and not ledger.pending.anyIt(it.paper.id == p.id):
      ledger.pending.add Registration(paper: p)
      app.msg = "dag: paper for review -- '" & p.title &
                "' -- wkbenchless ctl dag-review " & p.id[0 ..< 8] & " accept"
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
                                 signature: j{"signature"}.getStr()))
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
    for reg in ledger.pending: reply(paperJson(reg.paper))

proc onDagLedger(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## The host's whole ledger: a guest replaces its own with it.
  if isHost: return
  try:
    var l = Ledger(supply: 0)
    for p in j["papers"]:
      let paper = Paper(id: p["id"].getStr(), title: p["title"].getStr(),
                        authors: p["authors"].mapIt(it.getStr()),
                        citations: citationsOf(p), fee: p["fee"].getInt())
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
    for d in j{"declarations"}.getElems():
      try:
        l.recordDeclaration(Declaration(orcid: d["orcid"].getStr(),
                                        key: d["key"].getStr(),
                                        issued: d["issued"].getStr(),
                                        sig: d["sig"].getStr()))
      except LedgerError:
        discard                     # an invalid declaration is not adopted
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

proc declarationJson(d: Declaration): JsonNode =
  %*{"t": "dag-declaration", "orcid": d.orcid, "key": d.key,
     "issued": d.issued, "sig": d.sig}

proc declareMine(): string =
  ## Record this machine's declaration on the ledger and send it to peers.
  let d = myIdentity.declare(now().format("yyyy-MM-dd"))
  ledger.recordDeclaration(d)
  collabBroadcast(declarationJson(d))
  "declared " & d.orcid & " -> " & d.key[0 ..< 20] & "…"

proc onDagDeclaration(app: var App; j: JsonNode; isHost: bool; reply, relay: CollabSend) =
  ## A peer's "this ORCID iD controls this key": relay it, record it if valid.
  relay(j)
  if not dagReady: return
  try:
    ledger.recordDeclaration(Declaration(orcid: j["orcid"].getStr(),
                                         key: j["key"].getStr(),
                                         issued: j["issued"].getStr(),
                                         sig: j["sig"].getStr()))
    app.msg = "dag: " & j["orcid"].getStr() & " declared a key"
  except LedgerError as e:
    app.msg = "dag declaration refused: " & e.msg
  except KeyError:
    app.msg = "dag: malformed dag-declaration message"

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
    elif l.genesisDoi.hasKey(key):
      result.add Citation(paperId: l.genesisDoi[key], doi: key)
    else:
      # try title match against committed papers
      for pid, p in l.papers:
        if p.title.toLowerAscii() == key.toLowerAscii():
          result.add Citation(paperId: pid)
          break

# -- ctl verbs ------------------------------------------------------------------
proc extend*(app: var App) =
  registerCollabHandler("dag-paper", onDagPaper)
  registerCollabHandler("dag-review", onDagReview)
  registerCollabHandler("dag-declaration", onDagDeclaration)
  registerCollabHandler("dag-sync-request", onDagSyncRequest)
  registerCollabHandler("dag-ledger", onDagLedger)
  onPeerJoined(proc(a: var App; send: CollabSend) =
    if dagReady:                      # a new guest gets the ledger and the queue
      send(ledgerJson(ledger))
      for reg in ledger.pending: send(paperJson(reg.paper)))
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
      if dagReady and ledger.orcidOf(myIdentity.keyId) != myIdentity.orcid:
        try:
          result.add "\n" & declareMine()
        except LedgerError as e:
          result.add "\ndeclaration refused: " & e.msg
      a.msg = result.splitLines()[0])

  registerCtlVerb("dag-init", "create a ledger: <supply> <id1,id2,...|me> [--signed]",
    proc(a: var App; args: seq[string]; body: string): string =
      if args.len < 2: return "usage: dag-init <supply> <id1,id2,...> [--signed]"
      let supply = try: parseInt(args[0]) except: 1000
      var ids = args[1].split(",").mapIt(it.strip)
      if "me" in ids:
        if not loadMyIdentity():
          return "dag: 'me' needs a key -- dag-identity <your ORCID iD> first"
        ids = ids.mapIt(if it == "me": myIdentity.keyId else: it)
      ledger = newLedger(supply, ids)
      ledger.requireSignatures = "--signed" in args
      dagReady = true
      if loadMyIdentity():
        try: discard declareMine() except LedgerError: discard
      a.msg = "dag: ledger created, supply=" & $supply & ", " & $ids.len &
              " members" & (if ledger.requireSignatures: ", signed reviews" else: "")
      a.msg)

  registerCtlVerb("dag-import", "import a paper by DOI: <doi> <title>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger (run dag-init first)"
      if args.len < 2: return "usage: dag-import <doi> <title>"
      let authors = if body.len > 0: body.splitLines().filterIt(it.len > 0) else: @["imported"]
      ledger.importPaper(args[0], args[1].join(" "), authors)
      a.msg = "dag: imported '" & args[1] & "' (DOI: " & args[0] & ")"
      a.msg)

  registerCtlVerb("dag-submit", "submit the current org buffer as a paper",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger (run dag-init first)"
      let (title, authors, citeKeys) = a.extractPaper()
      if title.len == 0: return "dag: no #+TITLE: header"
      if authors.len == 0: return "dag: no #+AUTHOR: header"
      let citations = ledger.resolveCitations(citeKeys)
      if citations.len == 0:
        return "dag: no citable references found (" & $citeKeys.len &
               " cite keys, 0 resolvable -- dag-import first?)"
      try:
        let p = makePaper(title, ledger.resolveAuthors(authors), citations)
        ledger.submit(p)
        collabBroadcast(paperJson(p))       # to the reviewers in the session
        a.msg = "dag: submitted '" & title & "' (" & $citations.len &
                " citations) -- id=" & p.id[0 ..< 8] &
                " -- awaiting " & $minReviewers & " reviews"
        result = p.id
      except LedgerError as e:
        result = "dag: " & e.msg)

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
        let review =
          if haveIdentity: myIdentity.signReview(pid, verdict)
          else: Review(paperId: pid, reviewerId: reviewer, verdict: verdict)
        ledger.addReview(pid, review)
        # broadcast the review to collab peers
        collabBroadcast(%*{"t": "dag-review", "paperId": pid,
                           "reviewer": review.reviewerId, "verdict": $verdict,
                           "comment": review.comment,
                           "signature": review.signature})
        # check if ready to commit
        for i in 0 ..< ledger.pending.len:
          if ledger.pending[i].paper.id == pid:
            if ledger.readyToCommit(ledger.pending[i]):
              var reg = ledger.pending[i]
              ledger.commit(reg)
              a.msg = "dag: committed '" & reg.paper.title & "'"
              # inject the #+DAG_ID: header into the org file
              let text = a.ed.fullText()
              if text.orgHeader("DAG_ID").len == 0:
                a.ed.gotoPos(0)
                a.ed.insertText("#+DAG_ID: " & reg.paper.id & "\n")
              result = "committed"
            elif verdict == rvSendBack:
              a.msg = "dag: sent back for amendments"
              result = a.msg
            else:
              a.msg = "dag: review recorded (" & $ledger.pending[i].acceptCount &
                      "/" & $minReviewers & " accepts)"
              result = a.msg
            return
        result = "dag: review recorded"
      except LedgerError as e:
        result = "dag: " & e.msg)

  registerCtlVerb("dag-status", "ledger summary",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      var lines: seq[string]
      lines.add "papers: " & $ledger.papers.len
      lines.add "pending: " & $ledger.pending.len
      lines.add "supply: " & $ledger.supply
      lines.add "balances:"
      for id, bal in ledger.balances:
        lines.add "  " & id & ": " & $bal
      lines.join("\n"))

  registerCtlVerb("dag-pending", "list pending registrations",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if ledger.pending.len == 0: return "dag: no pending papers"
      var lines: seq[string]
      for reg in ledger.pending:
        lines.add reg.paper.id[0 ..< 8] & "  '" & reg.paper.title &
                 "'  (" & $reg.acceptCount & "/" & $minReviewers & " accepts)"
      lines.join("\n"))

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
        ledger.faucet(args[0])
        a.msg = "dag: faucet gave " & $faucetAmount & " coins to " & args[0]
        result = a.msg
      except LedgerError as e:
        result = "dag: " & e.msg)

  registerCtlVerb("dag-transfer", "invite a new author: <from> <to> <amount>",
    proc(a: var App; args: seq[string]; body: string): string =
      if not dagReady: return "dag: no ledger"
      if args.len < 3: return "usage: dag-transfer <from> <to> <amount>"
      let amount = try: parseInt(args[2]) except: 0
      try:
        ledger.transfer(args[0], args[1], amount)
        a.msg = "dag: transferred " & $amount & " from " & args[0] & " to " & args[1]
        result = a.msg
      except LedgerError as e:
        result = "dag: " & e.msg)

  registerCtlVerb("dag-sync", "request the full ledger from the collab host",
    proc(a: var App; args: seq[string]; body: string): string =
      if not collabConnected(): return "dag: not in a collab session (tox-join first)"
      collabBroadcast(%*{"t": "dag-sync-request"})
      "dag: asked the host for its ledger")

  # commands for interactive use
  defcommand("dag-submit", "Submit this buffer as a paper to the DAG",
             proc(a: var App) =
    if not dagReady:
      a.msg = "dag: no ledger (wkbenchless ctl dag-init first)"; return
    let (title, authors, citeKeys) = a.extractPaper()
    if title.len == 0:
      a.msg = "dag: no #+TITLE: header"; return
    if authors.len == 0:
      a.msg = "dag: no #+AUTHOR: header"; return
    let citations = ledger.resolveCitations(citeKeys)
    if citations.len == 0:
      a.msg = "dag: no citable references (" & $citeKeys.len &
              " keys, 0 resolvable)"; return
    try:
      let p = makePaper(title, ledger.resolveAuthors(authors), citations)
      ledger.submit(p)
      collabBroadcast(paperJson(p))         # to the reviewers in the session
      a.msg = "dag: submitted '" & title & "' -- " &
              $citations.len & " citations, id=" & p.id[0 ..< 8]
    except LedgerError as e:
      a.msg = "dag: " & e.msg)
  defcommand("dag-status", "Show the DAG ledger status",
             proc(a: var App) =
    a.msg = "dag: " & $ledger.papers.len & " papers, " &
            $ledger.pending.len & " pending")
