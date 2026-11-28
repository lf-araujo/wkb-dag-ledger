## The whole flow through feeds: declarations, imports by witnesses, a paper
## with a co-author not on Cartouche, its reviews and acceptance, and a
## preprint attested by the witnesses. Every record is written in its
## author's own feed; five peers gossip; three witnesses checkpoint. The
## ledger each peer builds must agree with the others and with the one the
## same records give when applied directly, as an archive does.
##   nim c -r --hints:off --path:src tests/test_feeds_flow.nim

import std/[json, strutils, tables]
import std/sets
import wkbdag, wkbidentity, wkbrecords, wkbfeeds, wkbstate

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

let ana = newIdentity("0000-0002-1825-0097")
let ben = newIdentity("0000-0002-1694-233X")
const carla = "0000-0001-5000-0007"                 # not on Cartouche
let w1 = newIdentity("0000-0001-5109-3700")
let w2 = newIdentity("0000-0002-9079-593X")
let w3 = newIdentity("0000-0003-1419-2405")
let witnesses = @[w1.keyId, w2.keyId, w3.keyId]
const quorum = 2

var g = newLedger(500, @[ana.keyId, ben.keyId, w1.keyId, w2.keyId, w3.keyId])
g.requireSignatures = true
let genesis = genesisRecord(g)

# peers: 0 ana, 1 ben, 2 w1, 3 w2, 4 w3
var ps = newSeq[Peer](5)
var direct: seq[JsonNode]                   # the same records, as an archive would take them
var clock = 10_000'i64
proc tick(): int64 = (inc clock; clock)

proc put(i: int; id: Identity; record: JsonNode; cites: seq[string] = @[]): Entry =
  direct.add record
  ps[i].write(id, record, tick(), cites)

proc spread() =
  for _ in 0 .. 1:
    for i in 0 ..< ps.len - 1: syncPair(ps[i], ps[i + 1])
    for i in countdown(ps.len - 1, 1): syncPair(ps[i], ps[i - 1])

proc round() =
  discard ps[2].writeCheckpoint(w1, witnesses, tick())
  spread()
  discard ps[3].writeCheckpoint(w2, witnesses, tick())
  spread()
  discard ps[4].writeCheckpoint(w3, witnesses, tick())
  spread()

# declarations, each in its own feed
for (i, id) in [(0, ana), (1, ben), (2, w1), (3, w2), (4, w3)]:
  discard put(i, id, declarationRecord(id.declare("2026-11-26")))
spread()

# a witness imports the work the paper cites; ben tries to import one himself
discard put(2, w1, importRecord("10.1/old", "An older work", @["E. Elder"], @[""]))
let forgedImport = ps[1].write(ben, importRecord("10.1/forged", "Mine", @["Ben"], @[ben.declare("x").orcid]),
                               tick())
spread()

# the inaugural paper: ana and ben, with carla listed by ORCID iD
let p1 = makePaper("The inaugural paper", @[ana.keyId, ben.keyId, carla], @[],
                   content = contentHash("inaugural text"), print = textPrint("inaugural text"),
                   references = @[Reference(doi: "10.1/old", text: "Elder, An older work")])
let anaSign = put(0, ana, signoffRecord(ana.signSignoff(p1.id)))
let carlaConsent = put(0, ana, consentRecord(ana.signConsent(p1.id, carla, "outside")))
let benSign = put(1, ben, signoffRecord(ben.signSignoff(p1.id)))
spread()
let p1Entry = put(0, ana, paperRecord(p1), cites = @[anaSign.hashOf, carlaConsent.hashOf,
                                                      benSign.hashOf])
check "the witnesses would import its references", "10.1/old" in p1Entry.body.referenceDois
spread()
round()

# three reviews, each in its reviewer's feed, citing the paper
for (i, id) in [(2, w1), (3, w2), (4, w3)]:
  discard put(i, id, reviewRecord(id.signReview(p1.id, rvAccept)), cites = @[p1Entry.hashOf])
spread()
round()

# a preprint by ben: it waits for the witnesses' ORCID checks
let p2 = makePaper("An early result", @[ben.keyId], @[Citation(paperId: p1.id)],
                   content = contentHash("early text"), print = textPrint("early text"))
let benSign2 = put(1, ben, signoffRecord(ben.signSignoff(p2.id)))
let p2Entry = put(1, ben, preprintRecord(p2), cites = @[benSign2.hashOf, p1Entry.hashOf])
spread()
round()
var (l, refused) = replayFinal(genesis, ps[0].finalItems(witnesses, quorum), witnesses, quorum)
check "the preprint waits for the ORCID checks", not l.isPreprint(p2.id)
discard ps[2].attest(w1, p2Entry.hashOf, ok = true, at = tick())
discard ps[3].attest(w2, p2Entry.hashOf, ok = true, at = tick())
spread()
round()
round()

(l, refused) = replayFinal(genesis, ps[0].finalItems(witnesses, quorum), witnesses, quorum)
check "declarations are in", l.declarations.len == 5
check "the witness's import is in", l.genesisDoi.hasKey("10.1/old")
var importRefused = false
for (it, why) in refused:
  if it.hash == forgedImport.hashOf and "imported by the witnesses" in why: importRefused = true
check "an import from someone else is refused", importRefused and
  not l.genesisDoi.hasKey("10.1/forged")
check "carla is covered by ana's consent", l.consents.getOrDefault(p1.id).len == 1
check "the inaugural paper is accepted after three reviews", l.isCommitted(p1.id)
check "the attested preprint is posted", l.isPreprint(p2.id)
check "nothing else was refused", refused.len == 1

# a witness imports a reference only after it sees the paper: the import
# still comes first in the final order
let p3 = makePaper("A later paper", @[ana.keyId], @[Citation(paperId: p1.id)],
                   content = contentHash("later text"), print = textPrint("later text"),
                   references = @[Reference(doi: "10.1/later", text: "Late, A work")])
let anaSign3 = put(0, ana, signoffRecord(ana.signSignoff(p3.id)))
let p3Entry = put(0, ana, paperRecord(p3), cites = @[anaSign3.hashOf])
spread()
let lateImport = put(2, w1, importRecord("10.1/later", "A work", @["L. Late"], @[""]))
spread()
round()
var at3, atImport = -1
for i, it in ps[0].finalItems(witnesses, quorum):
  if it.hash == p3Entry.hashOf: at3 = i
  if it.hash == lateImport.hashOf: atImport = i
check "an import written after the paper is placed before it", atImport >= 0 and at3 > atImport

# an import that cites the paper (the witness had seen it) cannot go first:
# both are still placed, the import after
let p4 = makePaper("Another paper", @[ana.keyId], @[Citation(paperId: p1.id)],
                   content = contentHash("another text"), print = textPrint("another text"),
                   references = @[Reference(doi: "10.1/cited", text: "Cited, A work")])
let anaSign4 = put(0, ana, signoffRecord(ana.signSignoff(p4.id)))
let p4Entry = put(0, ana, paperRecord(p4), cites = @[anaSign4.hashOf])
spread()
let citingImport = put(2, w1, importRecord("10.1/cited", "A work", @["C. Cited"], @[""]),
                       cites = @[p4Entry.hashOf])
spread()
round()
var at4, atCiting = -1
for i, it in ps[0].finalItems(witnesses, quorum):
  if it.hash == p4Entry.hashOf: at4 = i
  if it.hash == citingImport.hashOf: atCiting = i
check "an import citing the paper is placed after it, and nothing stalls",
  at4 >= 0 and atCiting > at4
(l, refused) = replayFinal(genesis, ps[0].finalItems(witnesses, quorum), witnesses, quorum)

var alike = true
for p in ps:
  let (l2, _) = replayFinal(genesis, p.finalItems(witnesses, quorum), witnesses, quorum)
  if l2.balances != l.balances or l2.papers.len != l.papers.len or
     l2.preprints.len != l.preprints.len: alike = false
check "every peer builds the same ledger", alike

# the same records, applied directly in the order written (as an archive)
var a = replay(@[genesis])
for r in direct: discard a.applyRecord(r, first = false)
check "the feeds give the ledger the archive gives",
  a.balances == l.balances and a.isCommitted(p1.id) and a.isPreprint(p2.id) and
  a.papers.len == l.papers.len

# -- state roots: witnesses report and confirm them ---------------------------------------------
discard ps[2].writeCheckpoint(w1, witnesses, tick(), genesis, quorum)
spread()
discard ps[3].writeCheckpoint(w2, witnesses, tick(), genesis, quorum)
spread()
discard ps[4].writeCheckpoint(w3, witnesses, tick(), genesis, quorum)
spread()
let (n, root) = ps[0].agreedRoot(witnesses, quorum)
check "two witnesses agree on a state root", n > 0 and root.len == 64
let full = stateAt(genesis, ps[0].finalItems(witnesses, quorum), n, witnesses, quorum)
check "it is the root of the state after those final records", full.stateRoot == root

# -- a light peer: ben keeps his feed, the witnesses' and his slice ----------------------------
var light = ps[1]
let before = light.feeds.len
check "a slice of 0 digits is everyone's", ana.keyId.inSlice(ben.keyId, 0)
check "and a key is always in its own slice", ben.keyId.inSlice(ben.keyId, 4)
light.trim(ben.keyId, initHashSet[string](), witnesses, digits = 64)   # a slice of one: himself
check "trimming drops the feeds ben does not need", light.feeds.len < before and
  light.feeds.hasKey(ben.keyId) and light.feeds.hasKey(w1.keyId) and not light.feeds.hasKey(ana.keyId)
check "he still sees his own records become final",
  light.isFinal(ben.keyId, benSign.seq, witnesses, quorum)
let (got, proof) = answer(genesis, ps[2], n, "committed/" & p1.id, witnesses, quorum)
check "a full peer answers: the inaugural paper is accepted, with a proof",
  got and light.checkAnswer(proof, witnesses, quorum)
let (got2, balance) = answer(genesis, ps[3], n, "balance/" & ana.keyId, witnesses, quorum)
check "and gives ana's balance, checked the same way",
  got2 and light.checkAnswer(balance, witnesses, quorum) and balance.value == $full.balances[ana.keyId]
var lie = balance
lie.value = $(full.balances[ana.keyId] + 1)
check "a changed answer fails the proof", not light.checkAnswer(lie, witnesses, quorum)
let (_, stale) = answer(genesis, ps[2], 1, "balance/" & ana.keyId, witnesses, quorum)
check "an answer from another state fails too", not light.checkAnswer(stale, witnesses, quorum)
let (absent, _) = answer(genesis, ps[2], n, "committed/nothing", witnesses, quorum)
check "a key that is not in the state has no proof", not absent

if fails > 0:
  echo $fails, " FAILURES"
  quit 1
echo "all ok"
