## wkbrecords.nim -- ledger records as JSON, and replaying them.
##
## The ledger is the result of applying an ordered log of records:
## genesis first, then declarations, imports, sign-offs, submissions,
## reviews, draw extensions. The same JSON travels between editors in a
## collab session and is what an archive peer stores, so any peer that
## replays an archive's log gets the archive's ledger, and two archives
## agree exactly when their state roots (a hash chain over the log) do.
##
## `applyRecord` is the single place that turns a record into ledger
## changes; it raises LedgerError for anything the ledger would refuse,
## and for malformed records.

import std/[json, sequtils, strutils, tables]
import wkbdag, wkbsodium

const
  rkGenesis* = "dag-genesis"
  rkDeclaration* = "dag-declaration"
  rkImport* = "dag-import"
  rkFaucet* = "dag-faucet"
  rkSignoff* = "dag-signoff"
  rkConsent* = "dag-consent"
  rkPaper* = "dag-paper"
  rkReview* = "dag-review"
  rkExtend* = "dag-extend"
  rkRevocation* = "dag-revocation"
  rkRevision* = "dag-revision"
  rkHistory* = "dag-history"
  rkEndorsement* = "dag-endorsement"
  rkClaim* = "dag-claim"
  rkWithdraw* = "dag-withdraw"
  rkTransfer* = "dag-transfer"
  rkStand* = "dag-stand"
  rkPreprint* = "dag-preprint"
  rkResubmission* = "dag-resubmission"
  rkStatus* = "dag-status"             ## one person's vote: concern, resolves, retracts
  rkAnswer* = "dag-answer"             ## an author's answer to a concern
  recordKinds* = [rkGenesis, rkDeclaration, rkImport, rkFaucet, rkSignoff, rkConsent,
                  rkPaper, rkReview, rkExtend, rkRevocation, rkRevision, rkHistory,
                  rkEndorsement, rkClaim, rkWithdraw, rkTransfer, rkStand, rkPreprint,
                  rkResubmission, rkStatus, rkAnswer]

# -- hashes --------------------------------------------------------------------

proc blake2b256*(data: string): string =
  ## BLAKE2b-256 of `data`, hex: blob addresses and the state root.
  ensureSodium()
  var h: array[32, byte]
  if crypto_generichash(addr h[0], csize_t(32), data.bytesPtr, data.len.culonglong,
                        nil, 0) != 0:
    raise newException(LibraryError, "hash failed")
  for b in h: result.add b.toHex(2).toLowerAscii

proc nextRoot*(root, record: string): string =
  ## The state root after appending `record` (its exact stored text).
  blake2b256(root & "\n" & record)

const emptyRoot* = ""

# -- encoding ------------------------------------------------------------------

proc genesisRecord*(l: Ledger): JsonNode =
  # the founders' supply; the funder's allocation is its own field
  %*{"t": rkGenesis,
     "supply": (l.supply - l.balances.getOrDefault(treasuryId)) div coinUnit,
     "founders": l.founders,
     "requireSignatures": l.requireSignatures, "byRule": l.byRule,
     "drawSize": l.drawSize, "drawMin": l.drawMin, "fieldMin": l.fieldMin,
     "reviewDays": l.reviewDays,
     "trustFloor": l.trustFloor, "funders": l.funders, "funderQuorum": l.funderQuorum,
     "funderAllocation": l.balances.getOrDefault(treasuryId) div coinUnit,
     "councilSeats": l.councilSeats, "councilQuorum": l.councilQuorum,
     "councilYears": l.councilYears, "councilFrom": l.councilFrom}

proc declarationRecord*(d: Declaration): JsonNode =
  %*{"t": rkDeclaration, "orcid": d.orcid, "key": d.key, "issued": d.issued,
     "ring": d.ring, "tox": d.tox, "sig": d.sig}

proc importRecord*(doi, title: string; authors: seq[string];
                   orcids: seq[string] = @[]): JsonNode =
  %*{"t": rkImport, "doi": doi, "title": title, "authors": authors, "orcids": orcids}

proc faucetRecord*(toId: string; signature = ""): JsonNode =
  %*{"t": rkFaucet, "to": toId, "signature": signature}

proc faucetClaim*(id: Identity): JsonNode =
  ## A key's own faucet claim (signed ledgers): once per ORCID iD.
  faucetRecord(id.keyId, id.sign(faucetText(id.keyId)))

proc signoffRecord*(s: SignOff): JsonNode =
  result = %*{"t": rkSignoff, "paperId": s.paperId, "signer": s.signer,
              "signature": s.signature}
  if s.roles.len > 0: result["roles"] = %s.roles

proc consentRecord*(c: Consent): JsonNode =
  %*{"t": rkConsent, "paperId": c.paperId, "author": c.author,
     "attester": c.attester, "basis": c.basis, "due": c.due,
     "signature": c.signature}

proc paperRecord*(p: Paper; extensions = 0): JsonNode =
  result = %*{"t": rkPaper, "id": p.id, "title": p.title, "authors": p.authors,
     "content": p.content, "blob": p.blob, "extensions": extensions,
     "references": p.references.mapIt(%*{"doi": it.doi, "text": it.text}),
     "artifacts": p.artifacts.mapIt(%*{"name": it.name, "address": it.address}),
     "citations": p.citations.mapIt(%*{"paperId": it.paperId, "doi": it.doi})}
  if p.print.len > 0: result["print"] = %p.print

proc preprintRecord*(p: Paper; publication = ""): JsonNode =
  ## A paper posted without review (its authors' sign-offs go first);
  ## `publication`: the archive address of its page, if stored.
  result = paperRecord(p)
  result["t"] = %rkPreprint
  result.delete "extensions"
  if publication.len > 0: result["publication"] = %publication

proc reviewRecord*(r: Review): JsonNode =
  %*{"t": rkReview, "paperId": r.paperId, "reviewer": r.reviewerId,
     "verdict": $r.verdict, "comment": r.comment, "signature": r.signature,
     "ringSize": r.ringSize, "reproduced": r.reproduced, "commentsRef": r.commentsRef,
     "commentsKeys": r.commentsKeys}

proc extendRecord*(paperId: PaperId): JsonNode =
  %*{"t": rkExtend, "paperId": paperId}

proc answerRecord*(a: ConcernAnswer): JsonNode =
  %*{"t": rkAnswer, "paperId": a.paperId, "document": a.address, "signer": a.signer,
     "signature": a.signature}

proc statusVoteRecord*(v: StatusVote): JsonNode =
  %*{"t": rkStatus, "kind": $v.kind, "paperId": v.target, "reason": v.reason,
     "voter": v.voter, "signature": v.signature}

proc resubmissionRecord*(r: Resubmission): JsonNode =
  %*{"t": rkResubmission, "old": r.old, "paper": paperRecord(r.paper),
     "response": r.response, "signer": r.signer, "signature": r.signature}

proc revisionRecord*(r: Revision): JsonNode =
  %*{"t": rkRevision, "old": r.old, "paper": paperRecord(r.paper),
     "response": r.response, "signer": r.signer, "signature": r.signature}

proc historyRecord*(id: Identity; paperId: PaperId; address: string;
                    publication = ""): JsonNode =
  ## The review history of an accepted paper (and its published object),
  ## signed by an author.
  %*{"t": rkHistory, "paperId": paperId, "document": address,
     "publication": publication, "signer": id.keyId,
     "signature": id.sign(historyText(paperId, address, publication))}

proc claimRecord*(id: Identity; paperId, seed: PaperId; tag: string): JsonNode =
  ## A reviewer's claim of their pseudonym on a published paper.
  let (proof, signature) = id.signClaim(paperId, seed, tag)
  %*{"t": rkClaim, "paperId": paperId, "tag": tag, "key": id.keyId,
     "proof": proof, "signature": signature}

proc transferRecord*(fromId, toId: string; amount, seq: int;
                     signatures: openArray[(string, string)]): JsonNode =
  ## A transfer of `amount` micro-coins with its signatures -- one, the
  ## account's own key's; for the treasury, a quorum of the funders' keys
  ## (each made with signTransfer, collected among them) -- and the
  ## account's next number `seq`.
  var sigs = newJArray()
  for (signer, signature) in signatures:
    sigs.add %*{"signer": signer, "signature": signature}
  %*{"t": rkTransfer, "from": fromId, "to": toId, "amount": amount, "seq": seq,
     "signatures": sigs}

proc standRecord*(id: Identity; term: int): JsonNode =
  ## Offer to serve on the treasury council for a coming term.
  %*{"t": rkStand, "key": id.keyId, "term": term,
     "signature": id.sign(standText(id.keyId, term))}

proc withdrawRecord*(id: Identity; paperId: PaperId): JsonNode =
  ## An author takes a paper out of review.
  %*{"t": rkWithdraw, "paperId": paperId, "signer": id.keyId,
     "signature": id.signWithdrawal(paperId)}

proc endorsementRecord*(e: Endorsement): JsonNode =
  %*{"t": rkEndorsement, "endorser": e.endorser, "endorsed": e.endorsed,
     "issued": e.issued, "withdraw": e.withdraw, "signature": e.signature}

proc revocationRecord*(r: Revocation): JsonNode =
  %*{"t": rkRevocation, "key": r.key, "issued": r.issued, "reason": r.reason,
     "sig": r.sig}

# -- decoding ------------------------------------------------------------------

proc str(j: JsonNode; key: string): string =
  ## A required string field; LedgerError if missing or not a string.
  if j.kind != JObject or not j.hasKey(key) or j[key].kind != JString:
    raise newException(LedgerError, "record lacks '" & key & "'")
  j[key].getStr

proc strs(j: JsonNode; key: string): seq[string] =
  if j.kind != JObject or not j.hasKey(key) or j[key].kind != JArray:
    raise newException(LedgerError, "record lacks '" & key & "'")
  j[key].getElems.mapIt(it.getStr)

proc declarationOf*(j: JsonNode): Declaration =
  Declaration(orcid: j.str("orcid"), key: j.str("key"), issued: j.str("issued"),
              ring: j{"ring"}.getStr, tox: j{"tox"}.getStr, sig: j.str("sig"))

proc revocationOf*(j: JsonNode): Revocation =
  Revocation(key: j.str("key"), issued: j.str("issued"), reason: j{"reason"}.getStr,
             sig: j.str("sig"))

proc signoffOf*(j: JsonNode): SignOff =
  SignOff(paperId: j.str("paperId"), signer: j.str("signer"),
          signature: j.str("signature"), roles: j{"roles"}.getElems.mapIt(it.getStr))

proc paperOf*(j: JsonNode): Paper =
  ## The paper a record describes, with its id recomputed from the content:
  ## a record whose id does not match is refused.
  var citations: seq[Citation]
  if j{"citations"}.isNil or j["citations"].kind != JArray:
    raise newException(LedgerError, "record lacks 'citations'")
  for c in j["citations"]:
    citations.add Citation(paperId: c.str("paperId"), doi: c{"doi"}.getStr)
  var references: seq[Reference]
  for r in j{"references"}.getElems:
    references.add Reference(doi: r{"doi"}.getStr, text: r{"text"}.getStr)
  var artifacts: seq[Artifact]
  for a in j{"artifacts"}.getElems:
    artifacts.add Artifact(name: a{"name"}.getStr, address: a{"address"}.getStr)
  result = makePaper(j.str("title"), j.strs("authors"), citations,
                     content = j{"content"}.getStr, references = references,
                     artifacts = artifacts, print = j{"print"}.getStr)
  if j{"id"}.getStr.len > 0 and j["id"].getStr != result.id:
    raise newException(LedgerError, "paper id does not match its content")
  result.blob = j{"blob"}.getStr

proc reviewOf*(j: JsonNode): Review =
  let verdict =
    try: parseEnum[ReviewVerdict](j.str("verdict"))
    except ValueError: raise newException(LedgerError, "unknown verdict")
  Review(paperId: j.str("paperId"), reviewerId: j.str("reviewer"),
         verdict: verdict, comment: j{"comment"}.getStr,
         signature: j{"signature"}.getStr, ringSize: j{"ringSize"}.getInt,
         commentsRef: j{"commentsRef"}.getStr, reproduced: j{"reproduced"}.getStr,
         commentsKeys: j{"commentsKeys"}.getElems.mapIt(it.getStr))

# -- applying ------------------------------------------------------------------

proc commitIfReady(l: var Ledger; paperId: PaperId): bool =
  for i in 0 ..< l.pending.len:
    if l.pending[i].paper.id == paperId:
      if l.readyToCommit(l.pending[i]):
        var reg = l.pending[i]
        l.commit(reg)
        return true
      return false

proc applyRecord*(l: var Ledger; j: JsonNode; first: bool): string =
  ## Apply one record to `l`; returns what happened, in a few words.
  ## Genesis must come first and only first. Raises LedgerError if the
  ## record is malformed or the ledger refuses it (`l` is then unchanged
  ## for every kind except a review whose commit fails, which cannot
  ## happen: commit is attempted only when ready).
  let kind = j.str("t")
  if first != (kind == rkGenesis):
    raise newException(LedgerError,
      if first: "the log must start with genesis" else: "genesis only once")
  # the time the ordering archive stamped on the record (never backwards)
  if not first and j.kind == JObject and j.hasKey("at"):
    let at = j["at"].getBiggestInt(0)
    if at < l.now: raise newException(LedgerError, "record time goes backwards")
    l.now = at
    discard l.declineDue()            # review windows that closed meanwhile
    discard l.settleDue()             # retractions whose wait is over
  case kind
  of rkGenesis:
    var g = newLedger(j{"supply"}.getInt, j.strs("founders"),
                      j{"funders"}.getElems.mapIt(it.getStr), j{"funderAllocation"}.getInt,
                      j{"funderQuorum"}.getInt)
    g.requireSignatures = j{"requireSignatures"}.getBool
    g.byRule = j{"byRule"}.getBool
    g.drawSize = j{"drawSize"}.getInt(defaultDrawSize)
    g.drawMin = j{"drawMin"}.getInt(defaultDrawMin)
    g.reviewDays = j{"reviewDays"}.getInt(defaultReviewDays)
    g.fieldMin = j{"fieldMin"}.getInt(defaultFieldMin)
    g.trustFloor = j{"trustFloor"}.getBiggestInt(0)
    g.councilSeats = j{"councilSeats"}.getInt(defaultCouncilSeats)
    g.councilQuorum = j{"councilQuorum"}.getInt(defaultCouncilQuorum)
    g.councilYears = j{"councilYears"}.getInt(defaultCouncilYears)
    g.councilFrom = j{"councilFrom"}.getInt(defaultCouncilFrom)
    g.genesisAt = j{"at"}.getBiggestInt(0)
    g.now = g.genesisAt
    l = g
    "genesis: " & $g.founders.len & " founders"
  of rkDeclaration:
    let d = declarationOf(j)
    l.recordDeclaration(d)
    "declaration " & d.orcid
  of rkImport:
    let doi = j.str("doi")
    if l.genesisDoi.hasKey(doi.toLowerAscii):
      raise newException(LedgerError, "already imported: " & doi)
    l.importPaper(doi, j.str("title"), j.strs("authors"),
                  j{"orcids"}.getElems.mapIt(it.getStr))
    "import " & doi
  of rkFaucet:
    let to = j.str("to")
    l.faucet(to, j{"signature"}.getStr)
    "faucet " & to
  of rkSignoff:
    let s = signoffOf(j)
    l.recordSignoff(s)
    "sign-off on " & s.paperId
  of rkConsent:
    let c = Consent(paperId: j.str("paperId"), author: j.str("author"),
                    attester: j.str("attester"), basis: j.str("basis"),
                    due: j{"due"}.getStr, signature: j.str("signature"))
    l.recordConsent(c)
    "consent for " & c.author & " on " & c.paperId & " (" & c.basis & ")"
  of rkPaper:
    let p = paperOf(j)
    l.submit(p)
    "submitted " & p.id
  of rkPreprint:
    let p = paperOf(j)
    l.postPreprint(p, j{"publication"}.getStr)
    "preprint " & p.id
  of rkReview:
    let r = reviewOf(j)
    l.addReview(r.paperId, r)
    if l.closed.hasKey(r.paperId) and l.closed[r.paperId].declined:
      "declined " & r.paperId & ": " & l.closed[r.paperId].why
    elif l.commitIfReady(r.paperId): "committed " & r.paperId
    else: "review of " & r.paperId
  of rkRevision:
    if j{"paper"}.isNil: raise newException(LedgerError, "record lacks 'paper'")
    let r = Revision(old: j.str("old"), paper: paperOf(j["paper"]),
                     response: j{"response"}.getStr, signer: j.str("signer"),
                     signature: j.str("signature"))
    l.revise(r)
    "revised " & r.old & " -> " & r.paper.id
  of rkStatus:
    let kind = try: parseEnum[StatusKind](j.str("kind"))
               except ValueError: raise newException(LedgerError, "unknown status kind")
    let v = StatusVote(kind: kind, target: j.str("paperId"), reason: j{"reason"}.getStr,
                       voter: j.str("voter"), signature: j.str("signature"))
    let what = l.recordStatusVote(v)
    "vote " & $kind & " on " & v.target & (if what.len > 0: ": " & what else: "")
  of rkAnswer:
    let a = ConcernAnswer(paperId: j.str("paperId"), address: j.str("document"),
                          signer: j.str("signer"), signature: j.str("signature"))
    l.recordConcernAnswer(a)
    "answer to the concern on " & a.paperId
  of rkResubmission:
    if j{"paper"}.isNil: raise newException(LedgerError, "record lacks 'paper'")
    let r = Resubmission(old: j.str("old"), paper: paperOf(j["paper"]),
                         response: j{"response"}.getStr, signer: j.str("signer"),
                         signature: j.str("signature"))
    l.resubmit(r)
    "resubmitted " & r.old & " -> " & r.paper.id
  of rkTransfer:
    let (fromId, toId) = (j.str("from"), j.str("to"))
    let amount = j{"amount"}.getInt
    var sigs: seq[(string, string)]
    for x in j{"signatures"}.getElems:
      sigs.add (x{"signer"}.getStr, x{"signature"}.getStr)
    l.signedTransfer(fromId, toId, amount, j{"seq"}.getInt, sigs)
    "transferred " & formatCoins(amount) & " from " & fromId & " to " & toId
  of rkStand:
    let key = j.str("key")
    let term = j{"term"}.getInt
    l.stand(key, term, j.str("signature"))
    key & " stands for the council of term " & $term
  of rkWithdraw:
    let pid = j.str("paperId")
    l.withdraw(pid, j.str("signer"), j.str("signature"))
    "withdrawn " & pid
  of rkClaim:
    let pid = j.str("paperId")
    l.claimReview(pid, j.str("tag"), j.str("key"), j.str("proof"), j.str("signature"))
    "review of " & pid & " claimed by " & j.str("key")
  of rkEndorsement:
    let e = Endorsement(endorser: j.str("endorser"), endorsed: j.str("endorsed"),
                        issued: j.str("issued"), withdraw: j{"withdraw"}.getBool,
                        signature: j.str("signature"))
    l.recordEndorsement(e)
    (if e.withdraw: "endorsement withdrawn: " else: "endorsement: ") & e.endorsed
  of rkHistory:
    let pid = j.str("paperId")
    l.recordHistory(pid, j.str("document"), j.str("signer"), j.str("signature"),
                    j{"publication"}.getStr)
    "history of " & pid
  of rkRevocation:
    let r = revocationOf(j)
    l.recordRevocation(r)
    "revoked " & r.key
  of rkExtend:
    let pid = j.str("paperId")
    let why = l.whyNotExtend(pid)
    if why.len > 0: raise newException(LedgerError, "draw not widened: " & why)
    l.extendDraw(pid)
    "extended draw of " & pid
  else:
    raise newException(LedgerError, "unknown record kind: " & kind)

proc replay*(records: openArray[JsonNode]): Ledger =
  ## The ledger a log describes. Raises LedgerError at the first record
  ## that does not apply.
  for i, j in records:
    discard result.applyRecord(j, first = i == 0)
