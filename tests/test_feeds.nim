## Feeds, fork proofs, witness checkpoints and finality, with several peers
## in memory (no network).
##   nim c -r --hints:off --path:src tests/test_feeds.nim

import std/[json, random, strutils, tables]
import wkbdag, wkbidentity, wkbrecords, wkbfeeds

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

proc rec(kind, text: string): JsonNode = %*{"t": kind, "text": text}

let ana = newIdentity("0000-0002-1825-0097")
let ben = newIdentity("0000-0002-1694-233X")
let w1 = newIdentity("0000-0001-5109-3700")
let w2 = newIdentity("0000-0002-9079-593X")
let w3 = newIdentity("0000-0003-1419-2405")
let witnesses = @[w1.keyId, w2.keyId, w3.keyId]

# -- an entry and its signature --------------------------------------------------------
block:
  var a: Peer
  let e1 = a.write(ana, rec("dag-paper", "one"), at = 100)
  check "a first entry has no previous", e1.seq == 1 and e1.prev == ""
  let e2 = a.write(ana, rec("dag-signoff", "two"), at = 101, cites = @[e1.hashOf])
  check "the second chains to the first", e2.seq == 2 and e2.prev == e1.hashOf
  var b: Peer
  check "another peer takes it", b.add(e1) == arAdded and b.add(e2) == arAdded
  check "and only once", b.add(e2) == arDuplicate
  var forged = e2
  forged.body = rec("dag-signoff", "changed")
  var c: Peer
  discard c.add(e1)
  check "a changed body breaks the signature", c.add(forged) == arRefused
  var early = a.write(ana, rec("dag-x", "back"), at = 50)
  var d: Peer
  discard d.add(e1)
  discard d.add(e2)
  check "a clock that runs backwards is refused", d.add(early) == arRefused
  var e: Peer
  let ahead = Entry(author: ben.keyId, seq: 1, at: 100_000, body: rec("dag-x", "future"))
  var signed = ahead
  signed.sig = ben.sign(signed.entryText)
  check "a clock far ahead of ours is refused", e.add(signed, now = 1000) == arRefused

# -- out of order ---------------------------------------------------------------------
block:
  var a, b: Peer
  let e1 = a.write(ana, rec("dag-x", "1"), at = 1)
  let e2 = a.write(ana, rec("dag-x", "2"), at = 2)
  let e3 = a.write(ana, rec("dag-x", "3"), at = 3)
  check "an entry past a gap waits", b.add(e3) == arWaiting and b.head(ana.keyId) == 0
  discard b.add(e1)
  check "still waiting for the second", b.head(ana.keyId) == 1
  discard b.add(e2)
  check "the gap filled, the waiting entry follows", b.head(ana.keyId) == 3

# -- forks ------------------------------------------------------------------------------
block:
  var honest, liar, other: Peer
  let e1 = liar.write(ana, rec("dag-x", "1"), at = 1)
  discard honest.add(e1)
  let spendA = liar.write(ana, rec("dag-transfer", "5 coins to ben"), at = 2)
  var twin: Peer
  discard twin.add(e1)
  let spendB = twin.write(ana, rec("dag-transfer", "the same 5 coins to sam"), at = 2)
  check "two entries at one position", spendA.seq == spendB.seq and spendA.hashOf != spendB.hashOf
  discard honest.add(spendA)
  check "the second is a fork", honest.add(spendB) == arFork
  check "the key is frozen from the fork on",
    honest.forks.hasKey(ana.keyId) and honest.head(ana.keyId) == 1
  let later = liar.write(ana, rec("dag-x", "after"), at = 3)
  check "entries after the fork are ignored", honest.add(later) == arFrozen
  check "the proof checks out", honest.forks[ana.keyId].verifyFork
  discard other.add(e1)
  discard other.add(spendA)
  syncPair(honest, other)
  check "a peer that never saw the twin takes the proof",
    other.forks.hasKey(ana.keyId) and other.head(ana.keyId) == 1
  var bogus = ForkProof(a: spendA, b: spendA)
  var clean: Peer
  check "a proof of one entry twice is not a fork", not clean.addFork(bogus)

# -- gossip: five peers end up with the same feeds -------------------------------------
var peers = newSeq[Peer](5)
let authors = [ana, ben, w1, w2, w3]
block:
  randomize(7)
  var clock = 1000'i64
  for round in 0 ..< 6:
    for i, id in authors:
      inc clock
      discard peers[i].write(id, rec("dag-x", $i & "." & $round), at = clock)
    for _ in 0 ..< 4:
      let i = rand(4)
      var j = rand(4)
      if j == i: j = (i + 1) mod 5
      syncPair(peers[i], peers[j])
  for i in 0 ..< 4: syncPair(peers[i], peers[i + 1])
  for i in countdown(4, 1): syncPair(peers[i], peers[i - 1])
  var same = true
  for p in peers:
    if p.heads != peers[0].heads: same = false
  check "after gossip every peer holds every feed", same and peers[0].heads.len == 5 and
    peers[0].head(ana.keyId) == 6

# -- witnesses: final at two of three ----------------------------------------------------
block:
  # ana submits a paper; ben signs off on it, citing it
  let paper = peers[0].write(ana, rec("dag-paper", "the paper"), at = 2000)
  syncPair(peers[0], peers[1])
  let signoff = peers[1].write(ben, rec("dag-signoff", "on the paper"), at = 2001,
                               cites = @[paper.hashOf])
  syncPair(peers[1], peers[0])
  check "not final before any checkpoint",
    not peers[0].isFinal(ana.keyId, paper.seq, witnesses, 2)
  # the first witness sees both
  syncPair(peers[0], peers[2])
  discard peers[2].writeCheckpoint(w1, witnesses, at = 2010)
  syncPair(peers[2], peers[0])
  check "one witness is not enough", not peers[0].isFinal(ana.keyId, paper.seq, witnesses, 2)
  # the second witness too
  syncPair(peers[0], peers[3])
  discard peers[3].writeCheckpoint(w2, witnesses, at = 2011)
  syncPair(peers[3], peers[0])
  check "two checkpoints, but the second is not yet in another witness's history",
    not peers[0].isFinal(ana.keyId, paper.seq, witnesses, 2)
  # the third witness builds on both: the second checkpoint is stable
  syncPair(peers[3], peers[4])
  discard peers[4].writeCheckpoint(w3, witnesses, at = 2012)
  syncPair(peers[4], peers[0])
  check "two of three, once stable, make it final",
    peers[0].isFinal(ana.keyId, paper.seq, witnesses, 2) and
    peers[0].isFinal(ben.keyId, signoff.seq, witnesses, 2)
  # an anonymous review: loose, then covered by checkpoints
  let review = %*{"t": "dag-review", "verdict": "accept", "ring": "…"}
  let rh = peers[4].addLoose(review)
  syncPair(peers[4], peers[2])
  syncPair(peers[4], peers[3])
  syncPair(peers[2], peers[3])
  discard peers[2].writeCheckpoint(w1, witnesses, at = 2020)
  syncPair(peers[2], peers[3])
  discard peers[3].writeCheckpoint(w2, witnesses, at = 2021)
  syncPair(peers[3], peers[4])
  discard peers[4].writeCheckpoint(w3, witnesses, at = 2022)
  for i in 0 ..< 4: syncPair(peers[i], peers[i + 1])
  for i in countdown(4, 1): syncPair(peers[i], peers[i - 1])
  check "a loose review becomes final the same way", peers[0].isFinalLoose(rh, witnesses, 2)
  check "and belongs to no feed", not peers[0].index.hasKey(rh)
  # every peer orders the final entries alike
  let order0 = peers[0].finalItems(witnesses, 2)
  var alike = true
  for p in peers:
    let o = p.finalItems(witnesses, 2)
    if o.len != order0.len: alike = false
    else:
      for k in 0 ..< o.len:
        if o[k].hash != order0[k].hash: alike = false
  check "every peer computes the same final order", alike and order0.len > 0
  var paperAt, signoffAt = -1
  for k, e in order0:
    if e.hash == paper.hashOf: paperAt = k
    if e.hash == signoff.hashOf: signoffAt = k
  check "a sign-off comes after the paper it cites", paperAt >= 0 and signoffAt > paperAt
  var checkpointsIn = false
  for e in order0:
    if e.record{"t"}.getStr == rkCheckpoint: checkpointsIn = true
  check "checkpoints are not ledger records", not checkpointsIn

  # someone offline writes with an old clock; it arrives later: everything
  # already final keeps its place, the late entry goes after it
  var offline: Peer
  let sam = newIdentity("0000-0001-6187-6610")
  let late = offline.write(sam, rec("dag-x", "written offline"), at = 10)
  let before = peers[0].finalItems(witnesses, 2)
  syncPair(offline, peers[2])
  for i in 0 ..< 4: syncPair(peers[i], peers[i + 1])
  discard peers[2].writeCheckpoint(w1, witnesses, at = 2030)
  syncPair(peers[2], peers[3])
  discard peers[3].writeCheckpoint(w2, witnesses, at = 2031)
  syncPair(peers[3], peers[4])
  discard peers[4].writeCheckpoint(w3, witnesses, at = 2032)
  for i in countdown(4, 1): syncPair(peers[i], peers[i - 1])
  let after = peers[0].finalItems(witnesses, 2)
  var prefix = after.len > before.len
  for k in 0 ..< before.len:
    if after[k].hash != before[k].hash: prefix = false
  check "a late entry with an old clock moves nothing already final", prefix
  check "and is placed after it", after[^1].hash == late.hashOf and after[^1].at >= 2030

# -- the ledger from final records: coins leave only from their owner's feed ---------------
block:
  var g = newLedger(100, @[ana.keyId, ben.keyId])
  let genesis = genesisRecord(g)
  var pa, pb, pw1, pw2, pw3: Peer
  let give = transferRecord(ana.keyId, ben.keyId, 5 * coinUnit, 1,
                            [(ana.keyId, ana.signTransfer(ana.keyId, ben.keyId, 5 * coinUnit, 1))])
  discard pa.write(ana, give, at = 3000)
  # ben writes, in his own feed, a transfer out of ana's account (with her
  # signature copied from the one above, for another amount it would not
  # verify; here the same record, replayed from the wrong feed)
  discard pb.write(ben, give, at = 3001)
  for x in [addr pb, addr pw1, addr pw2, addr pw3]: syncPair(pa, x[])
  for x in [addr pa, addr pw1, addr pw2, addr pw3]: syncPair(pb, x[])
  discard pw1.writeCheckpoint(w1, witnesses, at = 3010)
  syncPair(pw1, pw2)
  discard pw2.writeCheckpoint(w2, witnesses, at = 3011)
  syncPair(pw2, pw3)
  discard pw3.writeCheckpoint(w3, witnesses, at = 3012)
  syncPair(pw3, pa)
  syncPair(pw2, pa)
  syncPair(pw1, pa)
  let (l, refused) = replayFinal(genesis, pa.finalItems(witnesses, 2), witnesses, 2)
  check "a transfer from its owner's feed is applied",
    l.balances.getOrDefault(ben.keyId) == l.balances.getOrDefault(ana.keyId) + 10 * coinUnit
  check "the same transfer from another key's feed is refused",
    refused.len == 1 and refused[0][0].author == ben.keyId and "another key" in refused[0][1]
  check "final records carry the time they became final", l.now >= 3011

# -- ORCID checks: a faucet claim waits for two witnesses' attestations ---------------------
block:
  let cara = newIdentity("0000-0001-5000-0007")
  let dan = newIdentity("0000-0003-1415-9269")
  var g = newLedger(100, @[ana.keyId])
  g.requireSignatures = true
  let genesis = genesisRecord(g)
  var pc, pd, pw1, pw2, pw3: Peer
  discard pc.write(cara, declarationRecord(cara.declare("2026-11-26")), at = 4000)
  let claim = pc.write(cara, faucetClaim(cara), at = 4001)
  discard pd.write(dan, declarationRecord(dan.declare("2026-11-26")), at = 4000)
  let bad = pd.write(dan, faucetClaim(dan), at = 4001)
  proc spread(ps: var seq[Peer]) =
    for _ in 0 .. 1:
      for i in 0 ..< ps.len - 1: syncPair(ps[i], ps[i + 1])
      for i in countdown(ps.len - 1, 1): syncPair(ps[i], ps[i - 1])
  var ps = @[pc, pd, pw1, pw2, pw3]
  ps.spread
  proc round(ps: var seq[Peer]; t: int64) =
    discard ps[2].writeCheckpoint(w1, witnesses, at = t)
    ps.spread
    discard ps[3].writeCheckpoint(w2, witnesses, at = t + 1)
    ps.spread
    discard ps[4].writeCheckpoint(w3, witnesses, at = t + 2)
    ps.spread
  ps.round(4010)
  var (l, refused) = replayFinal(genesis, ps[0].finalItems(witnesses, 2), witnesses, 2)
  check "a final faucet claim without attestations pays nothing yet",
    not l.balances.hasKey(cara.keyId) and refused.len == 0
  # two witnesses find cara's ORCID record in order, and dan's without a work
  discard ps[2].attest(w1, claim.hashOf, ok = true, at = 4020)
  discard ps[3].attest(w2, claim.hashOf, ok = true, at = 4021)
  discard ps[2].attest(w1, bad.hashOf, ok = false, at = 4022, note = "no published work")
  discard ps[3].attest(w2, bad.hashOf, ok = false, at = 4023, note = "no published work")
  ps.spread
  ps.round(4030)
  (l, refused) = replayFinal(genesis, ps[0].finalItems(witnesses, 2), witnesses, 2)
  check "two attestations pay the claim", l.balances.getOrDefault(cara.keyId) == faucetAmount
  check "two refusals refuse it", not l.balances.hasKey(dan.keyId) and
    refused.len == 1 and refused[0][0].hash == bad.hashOf
  var alike = true
  for p in ps:
    let (l2, _) = replayFinal(genesis, p.finalItems(witnesses, 2), witnesses, 2)
    if l2.balances != l.balances: alike = false
  check "every peer builds the same ledger", alike

if fails > 0:
  echo $fails, " FAILURES"
  quit 1
echo "all ok"
