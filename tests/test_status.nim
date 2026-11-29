## test_status -- concern, resolution and retraction by signed votes; a
## retracted paper earns nothing more; a retraction by others costs its
## authors and accepting reviewers trust, for good.
##   nim c -r --path:src tests/test_status.nim
import std/[json, sequtils, strutils, tables]
import wkbdag, wkbrecords

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

proc person(): Identity = newIdentity("0000-0002-1825-0097")
let alice = person()                         # the author
let rev = @[person(), person(), person()]    # her reviewers
let others = @[person(), person(), person(), person(), person(), person()]
var founders = @[alice.keyId]
for x in rev & others: founders.add x.keyId

proc ledger(): Ledger =
  result = newLedger(100 * founders.len, founders)
  result.importPaper("10.1/g", "G", @["elder@tox"])

proc publish(l: var Ledger; title: string; author: Identity; cites: seq[PaperId] = @[];
             reviewers = rev): Paper =
  var c = @[Citation(paperId: l.genesisDoi["10.1/g"])]
  for x in cites: c.add Citation(paperId: x)
  result = makePaper(title, @[author.keyId], c)
  l.submit(result)
  for r in reviewers:
    l.addReview(result.id, Review(paperId: result.id, reviewerId: r.keyId, verdict: rvAccept))
  for i in 0 ..< l.pending.len:
    if l.pending[i].paper.id == result.id:
      var reg = l.pending[i]
      l.commit(reg)
      break

proc vote(l: var Ledger; who: Identity; kind: StatusKind; target: PaperId; reason = ""): string =
  l.recordStatusVote(who.signStatusVote(kind, target, reason))

block retractionByOthers:
  var l = ledger()
  let p = l.publish("Flawed", alice)
  check "the accepting reviewers are on record", l.acceptedBy[p.id].len == 3
  let trustBefore = l.trustScores()
  # a concern needs three non-authors
  var refused = ""
  try: discard l.vote(alice, skConcern, p.id) except LedgerError as e: refused = e.msg
  check "an author cannot raise a concern on their own paper", "own paper" in refused
  refused = ""
  try: discard l.vote(others[0], skRetracts, p.id) except LedgerError as e: refused = e.msg
  check "others cannot vote to retract before a concern", "under concern" in refused
  discard l.vote(others[0], skConcern, p.id, "the data look fabricated")
  discard l.vote(others[1], skConcern, p.id)
  check "two votes are not a concern", l.status(p.id) == psCurrent
  check "the third makes it one", l.vote(others[2], skConcern, p.id) == "under concern" and
    l.status(p.id) == psUnderConcern
  for i in 0 ..< 5: discard l.vote(others[i], skRetracts, p.id)
  check "five votes, but the authors get their 60 days", l.status(p.id) == psUnderConcern
  l.now += concernDays * daySeconds
  check "then the ledger retracts it", l.settleDue() == @[p.id] and l.status(p.id) == psRetracted
  let trust = l.trustScores()
  check "its author's trust is halved",
    trust[alice.keyId] in trustBefore[alice.keyId] div 2 - 2 .. trustBefore[alice.keyId] div 2
  check "each accepting reviewer keeps 80%", rev.allIt(
    trust[it.keyId] in trustBefore[it.keyId] div 100 * 80 - 2 .. trustBefore[it.keyId] div 100 * 80)
  check "nobody else is touched", others.allIt(trust[it.keyId] == trustBefore[it.keyId])
  check "the cut is gone, not handed on",
    toSeq(trust.values).foldl(a + b, 0'i64) < toSeq(trustBefore.values).foldl(a + b, 0'i64)
  # it earns nothing more: a later paper citing it pays the treasury its share
  let treasury = l.balances.getOrDefault(treasuryId)
  let aliceCoins = l.balances[alice.keyId]
  discard l.publish("Citing it", others[5], @[p.id], reviewers = rev)
  check "a retracted paper earns nothing more",
    l.balances[alice.keyId] == aliceCoins and l.balances.getOrDefault(treasuryId) > treasury
  refused = ""
  try: discard l.vote(others[3], skRetracts, p.id) except LedgerError as e: refused = e.msg
  check "and it is retracted once", "already retracted" in refused
  # the hits stay: another trust computation, later, still has them
  check "for good", l.trustScores()[alice.keyId] == trust[alice.keyId]

block retractionByAuthors:
  var l = ledger()
  let p = l.publish("An honest error", alice)
  let before = l.trustScores()
  check "the author's own vote retracts it", l.vote(alice, skRetracts, p.id, "an error in table 2") ==
    "retracted by its authors" and l.status(p.id) == psRetracted
  check "with no trust hit for anyone", l.trustScores() == before

block resolved:
  var l = ledger()
  let p = l.publish("Questioned", alice)
  for i in 0 ..< 3: discard l.vote(others[i], skConcern, p.id)
  check "under concern", l.status(p.id) == psUnderConcern
  for i in 0 ..< 3: discard l.vote(others[i], skResolves, p.id, "the authors shared the data")
  check "three resolve it", l.status(p.id) == psCurrent and not l.concernSince.hasKey(p.id)
  discard l.vote(others[3], skConcern, p.id)
  check "the old concern votes are spent: one new vote is not a concern", l.status(p.id) == psCurrent
  var refused = ""
  try: discard l.vote(others[4], skRetracts, p.id) except LedgerError as e: refused = e.msg
  check "and nobody votes to retract without one", "under concern" in refused

block answered:
  var l = ledger()
  let p = l.publish("Answered", alice)
  let doc = repeat("ab", 32)                 # a stored document's address
  var refused = ""
  try: l.recordConcernAnswer(alice.signConcernAnswer(p.id, doc)) except LedgerError as e: refused = e.msg
  check "no answer without a concern", "not under concern" in refused
  for i in 0 ..< 3: discard l.vote(others[i], skConcern, p.id, "reason " & $i)
  refused = ""
  try: l.recordConcernAnswer(others[0].signConcernAnswer(p.id, doc)) except LedgerError as e: refused = e.msg
  check "only its authors answer", "only its authors" in refused
  l.recordConcernAnswer(alice.signConcernAnswer(p.id, doc))
  let c = l.concernOf(p.id)
  check "the concern shows its deadline, its reasons and the answer",
    c.until == l.concernSince[p.id] + concernDays * daySeconds and
    c.reasons == @["reason 0", "reason 1", "reason 2"] and
    c.answers.len == 1 and c.answers[0].address == doc and c.answers[0].signer == alice.keyId
  check "an answer's record keeps its signature",
    answerRecord(alice.signConcernAnswer(p.id, doc))["document"].getStr == doc

block records:
  let v = others[0].signStatusVote(skConcern, "PAPER", "a reason")
  let j = statusVoteRecord(v)
  check "a vote's record carries its signature", j["t"].getStr == rkStatus and
    j["kind"].getStr == "concern" and j["voter"].getStr == others[0].keyId and
    verify(v.voter, v.statusVoteText, j["signature"].getStr)

if fails > 0:
  echo fails, " FAILED"
  quit 1
echo "test_status: all ok"
