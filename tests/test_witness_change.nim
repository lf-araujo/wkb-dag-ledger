## Witness changes: absence, a change a quorum writes, the old key's
## checkpoints no longer counting, and the funders' fallback after a stall.
##   nim c -r --hints:off --path:src tests/test_witness_change.nim

import std/[json, sequtils]
import wkbdag, wkbidentity, wkbfeeds, wkbrecords

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

const day = 86400'i64

proc rec(text: string): JsonNode = %*{"t": "dag-x", "text": text}

let ana = newIdentity("0000-0002-1825-0097")
let founder = newIdentity("0000-0001-5109-3700")
let w1 = newIdentity("0000-0002-9079-593X")
let w2 = newIdentity("0000-0003-1419-2405")
let w3 = newIdentity("0000-0002-1694-233X")
let w4 = newIdentity("0000-0001-0000-0009")
let w5 = newIdentity("0000-0001-0000-0017")
let genesisSet = @[w1.keyId, w2.keyId, w3.keyId]

proc settle(p: var Peer; ws: seq[Identity]; at: int64) =
  ## The witnesses in `ws` checkpoint in turn, twice round, so what each
  ## holds is covered and stable.
  var t = at
  for _ in 0 .. 1:
    for w in ws:
      discard p.writeCheckpoint(w, genesisSet, t, quorum = 2)
      inc t

proc finalTexts(p: Peer): seq[string] =
  for it in p.finalItems(genesisSet, 2):
    if it.record{"t"}.getStr == "dag-x": result.add it.record{"text"}.getStr

var p: Peer
p.funders = @[founder.keyId]

# -- three witnesses, then one goes quiet ------------------------------------------------
discard p.write(ana, rec("first"), at = 1000)
p.settle(@[w1, w2, w3], 1010)
check "records become final with the three", p.finalTexts == @["first"]
check "nobody is absent", p.absentWitnesses(p.finalView(genesisSet, 2)).len == 0
# w3 stops; nothing happens for 20 days: a quiet network marks nobody absent
check "a quiet network: nobody absent", p.absentWitnesses(p.finalView(genesisSet, 2)).len == 0
# then records keep coming, and w1 and w2 confirm them for 8 days
for d in 1'i64 .. 8:
  discard p.write(ana, rec("day " & $d), at = 1000 + 20 * day + d * day)
  p.settle(@[w1, w2], 1010 + 20 * day + d * day)
check "the two still make records final", p.finalTexts.len == 9
check "after 7 days of the others' checkpoints, w3 is absent",
  p.absentWitnesses(p.finalView(genesisSet, 2)) == @[w3.keyId]

# -- one witness alone cannot change the set ----------------------------------------------
var t = 1000 + 30 * day
discard p.write(w1, witnessChangeBody(w2.keyId, w5.keyId, "TOX5", "w1 alone"), at = t)
p.settle(@[w1, w2], t + 10)
check "a change one witness wrote changes nothing", p.currentWitnesses(genesisSet, 2) == genesisSet

# -- two of three replace the absent one ---------------------------------------------------
t += day
discard p.write(w1, witnessChangeBody(w3.keyId, w4.keyId, "TOX4", "absent since day 20"), at = t)
discard p.write(w2, witnessChangeBody(w3.keyId, w4.keyId, "TOX4", "absent since day 20"), at = t + 1)
p.settle(@[w1, w2], t + 10)
let v = p.finalView(genesisSet, 2)
check "a change two of three wrote replaces w3 with w4",
  v.witnesses == @[w1.keyId, w2.keyId, w4.keyId] and v.changes.len == 1 and
  v.changes[0].tox == "TOX4" and v.changes[0].signers.len == 2 and not v.changes[0].byFunders
check "the change records are final, and the ledger ignores them",
  replayFinal(genesisRecord(newLedger(500, @[ana.keyId])), v.items, genesisSet, 2).refused.allIt(
    it[0].record{"t"}.getStr != rkWitnessChange)

# the old key comes back: its checkpoints no longer count
t += day
discard p.write(ana, rec("after the change"), at = t)
p.settle(@[w1, w3], t + 10)
check "w1 and the replaced w3 cannot make a record final", "after the change" notin p.finalTexts
p.settle(@[w1, w4], t + 100)
check "w1 and the new w4 can", "after the change" in p.finalTexts
check "the new set is not absent at once",
  p.absentWitnesses(p.finalView(genesisSet, 2)).len == 0

# another peer that holds the same feeds sees the same
var q: Peer
q.funders = p.funders
syncPair(p, q)
check "every peer computes the same set and order",
  q.currentWitnesses(genesisSet, 2) == p.currentWitnesses(genesisSet, 2) and
  q.finalItems(genesisSet, 2).mapIt(it.hash) == p.finalItems(genesisSet, 2).mapIt(it.hash)

# -- the funders' fallback -----------------------------------------------------------------
block:
  var s: Peer
  s.funders = @[founder.keyId]
  discard s.write(ana, rec("one"), at = 1000)
  s.settle(@[w1, w2, w3], 1010)
  let last = s.finalView(genesisSet, 2)
  # w2 and w3 gone: w1 alone cannot make anything final
  discard s.write(ana, rec("stuck"), at = 2000)
  s.settle(@[w1], 2010)
  check "one witness of three: stuck", "stuck" notin s.finalTexts
  var early = s
  discard early.funderWitnessChange(founder, genesisSet, 2, w2.keyId, w4.keyId, "TOX4",
                                    at = last.lastAt + 29 * day)
  check "the funders cannot replace a witness before 30 days",
    early.currentWitnesses(genesisSet, 2) == genesisSet
  discard s.funderWitnessChange(founder, genesisSet, 2, w2.keyId, w4.keyId, "TOX4",
                                at = last.lastAt + 31 * day)
  let fv = s.finalView(genesisSet, 2)
  check "after 30 days without a quorum the funders replace one",
    fv.witnesses == @[w1.keyId, w4.keyId, w3.keyId] and fv.changes.len == 1 and
    fv.changes[0].byFunders
  s.settle(@[w1, w4], last.lastAt + 32 * day)
  check "and the network moves again", "stuck" in s.finalTexts
  try:
    discard s.funderWitnessChange(founder, genesisSet, 2, w2.keyId, w5.keyId, "TOX5",
                                  at = last.lastAt + 33 * day)
    check "a key no longer a witness cannot be replaced", false
  except ValueError:
    check "a key no longer a witness cannot be replaced", true

block:
  # the witnesses are fine: the funders' change becomes an ordinary final
  # record and changes nothing
  var s: Peer
  s.funders = @[founder.keyId]
  discard s.write(ana, rec("one"), at = 1000)
  s.settle(@[w1, w2, w3], 1010)
  let last = s.finalView(genesisSet, 2)
  discard s.funderWitnessChange(founder, genesisSet, 2, w2.keyId, w4.keyId, "TOX4",
                                at = last.lastAt + 31 * day)
  s.settle(@[w1, w2, w3], last.lastAt + 31 * day + 10)
  check "with the witnesses working, the funders' change changes nothing",
    s.currentWitnesses(genesisSet, 2) == genesisSet
  check "someone who is not a funder cannot use the fallback", block:
    var r: Peer
    r.funders = @[founder.keyId]
    discard r.write(ana, rec("one"), at = 1000)
    r.settle(@[w1, w2, w3], 1010)
    let l = r.finalView(genesisSet, 2)
    discard r.funderWitnessChange(ana, genesisSet, 2, w2.keyId, w4.keyId, "TOX4",
                                  at = l.lastAt + 31 * day)
    r.currentWitnesses(genesisSet, 2) == genesisSet

if fails > 0:
  echo fails, " FAILED"
  quit 1
echo "all ok"
