## test_decline -- a rejection raises the bar; declines, resubmission,
## withdrawal and lookalikes (the text fingerprint).
##   nim c -r --path:src tests/test_decline.nim
import std/[algorithm, json, sequtils, strutils, tables]
import wkbdag, wkbrecords

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

proc text(seed, n: int): string =
  ## n made-up words, the same for the same seed
  var x = uint32(seed * 2654435761 + 1)
  for i in 0 ..< n:
    x = x xor (x shl 13); x = x xor (x shr 17); x = x xor (x shl 5)
    result.add "w" & $(x mod 5000) & " "

let base = text(1, 400)

# -- the fingerprint -----------------------------------------------------------
block:
  let words = base.splitWhitespace
  var oneWord = words
  oneWord[200] = "changed"
  var rewritten = words                    # a section rewritten: 30% in one stretch
  for i in 100 ..< 220: rewritten[i] = "new" & $i
  check "one word changed: the same text", similarity(textPrint(base), textPrint(oneWord.join(" "))) >= samePrint
  check "a section rewritten: still a lookalike",
    similarity(textPrint(base), textPrint(rewritten.join(" "))) >= likePrint and
    similarity(textPrint(base), textPrint(rewritten.join(" "))) < samePrint
  check "an unrelated text is not", similarity(textPrint(base), textPrint(text(2, 400))) < 0.1
  check "case and punctuation do not matter",
    textPrint("The Quick, brown fox!") == textPrint("the quick brown fox")

# -- a ledger where reviewers are drawn: alice writes, eight can review --------
let alice = newIdentity("0000-0002-1825-0097")
let me = alice.keyId
proc ledger(): Ledger =
  result = newLedger(900, @[me, "r1@tox", "r2@tox", "r3@tox", "r4@tox",
                            "r5@tox", "r6@tox", "r7@tox", "r8@tox"])
  result.byRule = true
  result.drawSize = 3
  result.drawMin = 3
  result.importPaper("10.1/g", "G", @["elder@tox"])

proc paper(l: Ledger; title, body: string): Paper =
  makePaper(title, @[me], @[Citation(paperId: l.genesisDoi["10.1/g"])],
            content = contentHash(body), print = textPrint(body))

proc reg(l: Ledger; id: PaperId): Registration =
  for r in l.pending:
    if r.paper.id == id: return r

proc review(l: var Ledger; id: PaperId; who: string; v: ReviewVerdict) =
  l.addReview(id, Review(paperId: id, reviewerId: who, verdict: v))

proc commitIfReady(l: var Ledger; id: PaperId): bool =
  for i in 0 ..< l.pending.len:
    if l.pending[i].paper.id == id and l.readyToCommit(l.pending[i]):
      var r = l.pending[i]
      l.commit(r)
      return true

block rejectionOutweighed:
  var l = ledger()
  let p = l.paper("A", base)
  l.submit(p)
  let first = l.reg(p.id).candidates
  check "three are drawn", first.len == 3
  l.review(p.id, first[0], rvReject)
  let c = l.reg(p.id)
  check "a rejection adds three seats", c.contested and c.candidates.len == 6 and
    c.candidates[0 ..< 3] == first
  check "and asks for five acceptances", l.acceptancesNeeded(c) == 5
  let before = l.balances[me]
  for who in c.candidates[1 .. 4]: l.review(p.id, who, rvAccept)
  check "four are not enough", not l.readyToCommit(l.reg(p.id))
  l.review(p.id, c.candidates[5], rvAccept)
  check "five outweigh the rejection", l.commitIfReady(p.id)
  check "the author pays the fee and the added seats",
    before - l.balances[me] == defaultFee + defaultFee * reviewerShare div 100

block rejecterAccepts:
  var l = ledger()
  let p = l.paper("B", base)
  l.submit(p)
  let cs = l.reg(p.id).candidates
  l.review(p.id, cs[0], rvReject)
  let v2 = l.paper("B", base & " and a fix")
  l.revise(signRevision(alice, p.id, v2))
  let c = l.reg(v2.id)
  l.review(v2.id, c.candidates[0], rvAccept)
  check "the rejecter accepting the revision withdraws it", l.reg(v2.id).rejecters.len == 0 and
    l.acceptancesNeeded(l.reg(v2.id)) == 3
  l.review(v2.id, c.candidates[1], rvAccept)
  l.review(v2.id, c.candidates[2], rvAccept)
  check "and three acceptances do", l.commitIfReady(v2.id)

block twoRejections:
  var l = ledger()
  let p = l.paper("C", base)
  l.submit(p)
  let cs = l.reg(p.id).candidates
  l.review(p.id, cs[0], rvReject)
  l.review(p.id, cs[1], rvReject)
  check "a second reviewer rejecting declines it", l.pending.len == 0 and
    l.closed[p.id].declined and not l.closed[p.id].final

block roundFallsShort:
  var l = ledger()
  let p = l.paper("D", base)
  l.submit(p)
  l.review(p.id, l.reg(p.id).candidates[0], rvReject)
  let v2 = l.paper("D", base & " revised")
  l.revise(signRevision(alice, p.id, v2))
  let cs = l.reg(v2.id).candidates
  var refused = false
  try: l.revise(signRevision(alice, v2.id, l.paper("D", base & " again")))
  except LedgerError: refused = true
  check "one revision after the rejection, no second", refused
  l.review(v2.id, cs[1], rvSendBack)
  check "still reachable: waits", l.pending.len == 1
  l.review(v2.id, cs[2], rvSendBack)
  check "out of reach after the revision: declined", l.pending.len == 0 and
    "fell short" in l.closed[v2.id].why

block notRevisedInTime:
  var l = ledger()
  let p = l.paper("E", base)
  l.submit(p)
  let cs = l.reg(p.id).candidates
  l.review(p.id, cs[0], rvReject)
  l.review(p.id, cs[1], rvSendBack)
  l.review(p.id, cs[2], rvSendBack)
  check "short, but it may still be revised", l.pending.len == 1
  l.now = l.reg(p.id).reviewDue(l)
  discard l.declineDue()
  check "the window closes unrevised: declined", l.pending.len == 0 and
    "not revised in time" in l.closed[p.id].why

block resubmission:
  var l = ledger()
  let p = l.paper("F", base)
  l.submit(p)
  let seed = l.reg(p.id).seed
  let cs = l.reg(p.id).candidates
  l.review(p.id, cs[0], rvReject)
  l.review(p.id, cs[1], rvReject)
  var why = ""
  try: l.submit(p) except LedgerError as e: why = e.msg
  check "the same file again is refused", "declined in review" in why
  why = ""
  try: l.submit(l.paper("A new title", base)) except LedgerError as e: why = e.msg
  check "so is the same text under a new title", "declined in review" in why
  why = ""
  try: l.submit(l.paper("F", text(9, 400))) except LedgerError as e: why = e.msg
  check "and the same title by the same author", "declined in review" in why
  let words = base.splitWhitespace
  var better = words
  for i in 100 ..< 220: better[i] = "new" & $i
  let r2 = l.paper("F", better.join(" "))
  why = ""
  try: l.resubmit(signResubmission(alice, p.id, r2))
  except LedgerError as e: why = e.msg
  check "it can come back only after 90 days", "90 days" in why
  l.now += resubmitWaitDays * daySeconds
  why = ""
  try: l.resubmit(signResubmission(alice, p.id, l.paper("F", base & " x")))
  except LedgerError as e: why = e.msg
  check "not unchanged", "unchanged" in why
  why = ""
  try: l.postPreprint(l.paper("F", base))
  except LedgerError as e: why = e.msg
  check "nor as a preprint", "cannot be posted as a preprint" in why
  l.resubmit(signResubmission(alice, p.id, r2))
  let c = l.reg(r2.id)
  check "the resubmission goes to the same reviewers, with six seats",
    c.seed == seed and c.candidates.len == 6 and c.candidates[0 ..< 3] == cs
  check "and needs five acceptances", l.acceptancesNeeded(c) == 5
  why = ""
  try: l.revise(signRevision(alice, r2.id, l.paper("F", "other")))
  except LedgerError as e: why = e.msg
  check "a resubmission is not revised", "not revised" in why
  l.review(r2.id, c.candidates[0], rvReject)
  check "a rejection alone leaves five seats: it waits", l.pending.len == 1
  l.review(r2.id, c.candidates[1], rvSendBack)
  check "out of reach: declined for good", l.pending.len == 0 and l.closed[r2.id].final
  l.now += resubmitWaitDays * daySeconds
  why = ""
  try: l.resubmit(signResubmission(alice, r2.id, l.paper("F", text(5, 400))))
  except LedgerError as e: why = e.msg
  check "it does not come back twice", "came back once" in why

block withdrawal:
  var l = ledger()
  let p = l.paper("G", base)
  l.submit(p)
  l.review(p.id, l.reg(p.id).candidates[0], rvReject)
  l.withdraw(p.id, me, signWithdrawal(alice, p.id))
  check "withdrawn after a rejection: declined", l.closed[p.id].declined

  let q = l.paper("H", text(3, 400))
  l.submit(q)
  let seed = l.reg(q.id).seed
  let cs = l.reg(q.id).candidates
  l.review(q.id, cs[0], rvSendBack)
  l.withdraw(q.id, me, signWithdrawal(alice, q.id))
  check "withdrawn after reviews: kept, not declined", l.closed.hasKey(q.id) and
    not l.closed[q.id].declined
  let words = text(3, 400).splitWhitespace
  var edited = words
  edited[10] = "tweak"
  let q2 = l.paper("H, retitled", edited.join(" "))
  l.submit(q2)
  check "its lookalike goes back to the same reviewers", l.reg(q2.id).seed == seed and
    l.reg(q2.id).candidates == cs and not l.reg(q2.id).contested
  check "with no higher bar", l.acceptancesNeeded(l.reg(q2.id)) == 3

  let fresh = l.paper("I", text(4, 400))
  l.submit(fresh)
  l.withdraw(fresh.id, me, signWithdrawal(alice, fresh.id))
  check "withdrawn before any review: nothing kept", not l.closed.hasKey(fresh.id)

block smallNetwork:
  # alice and three who can review: a rejection's three more seats cannot
  # be filled, so the paper waits; as people join, the draw takes them
  var l = newLedger(400, @[me, "r1@tox", "r2@tox", "r3@tox"])
  l.byRule = true
  l.drawSize = 3
  l.drawMin = 3
  l.importPaper("10.1/g", "G", @["elder@tox"])
  let p = l.paper("K", base)
  l.submit(p)
  let first = l.reg(p.id).candidates
  l.review(p.id, first[0], rvReject)
  check "the added seats stay empty in a small network", l.reg(p.id).candidates.len == 3 and
    l.seats(l.reg(p.id)) == 6
  l.review(p.id, first[1], rvAccept)
  l.review(p.id, first[2], rvAccept)
  l.now = l.reg(p.id).reviewDue(l) + daySeconds
  discard l.declineDue()
  check "it waits, not declined, for want of people", l.pending.len == 1
  # three newcomers publish a paper: now they can review
  for n in ["n1@tox", "n2@tox", "n3@tox"]: l.balances[n] = 20 * coinUnit
  let q = makePaper("Newcomers", @["n1@tox", "n2@tox", "n3@tox"],
                    @[Citation(paperId: l.genesisDoi["10.1/g"])])
  l.submit(q)
  for who in l.reg(q.id).candidates: l.review(q.id, who, rvAccept)
  check "the newcomers' paper is accepted", l.commitIfReady(q.id)
  let grown = l.reg(p.id)
  check "the draw takes them, after the ones it had", grown.candidates.len == 6 and
    grown.candidates[0 ..< 3] == first and
    grown.candidates[3 .. 5].sorted == @["n1@tox", "n2@tox", "n3@tox"]
  check "and the draw still checks", l.verifyDraw(grown)
  check "a new window for them", grown.drawnAt == l.now
  for who in grown.candidates[3 .. 5]: l.review(p.id, who, rvAccept)
  check "five of six: accepted", l.commitIfReady(p.id)

block records:
  var l = ledger()
  let p = l.paper("J", base)
  check "a paper record carries its fingerprint, and the id still checks",
    paperOf(paperRecord(p)).id == p.id and paperOf(paperRecord(p)).print == p.print
  let r = signResubmission(alice, p.id, p)
  let j = resubmissionRecord(r)
  check "a resubmission record names the declined paper", j["old"].getStr == p.id and
    j["t"].getStr == rkResubmission

if fails > 0:
  echo fails, " FAILED"
  quit 1
echo "test_decline: all ok"
