## Ledger records: encoding, replay, the genesis rule, and state roots.
##   nim c -r --hints:off --path:src tests/test_records.nim

import std/[json, tables]
import wkbdag, wkbrecords

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

proc refused(l: var Ledger; j: JsonNode; first = false): bool =
  try:
    discard l.applyRecord(j, first)
    false
  except LedgerError:
    true

block:
  let alice = newIdentity("0000-0002-1825-0097")
  let bob = newIdentity("0000-0002-1694-233X")
  let carol = newIdentity("0000-0001-5109-3700")
  let dave = newIdentity("0000-0002-9079-593X")
  var g = newLedger(400, @[alice.keyId, bob.keyId, carol.keyId, dave.keyId])
  g.requireSignatures = true

  var log: seq[JsonNode]
  log.add genesisRecord(g)
  for p in [alice, bob, carol, dave]:
    log.add declarationRecord(p.declare("2026-11-25"))
  log.add importRecord("10.11/genesis", "G11", @["elder"])

  var l = replay(log)
  let paper = makePaper("Replayed", @[alice.keyId],
                        @[Citation(paperId: l.genesisDoi["10.11/genesis"])],
                        content = contentHash("text"))
  log.add signoffRecord(alice.signSignoff(paper.id))
  log.add paperRecord(paper)
  for r in [bob, carol, dave]:
    log.add reviewRecord(r.signReview(paper.id, rvAccept))
  l = replay(log)
  check "replay commits the paper", l.isCommitted(paper.id)
  check "replay keeps declarations", l.declarations.len == 4
  # the cited work is imported and its author has no ORCID iD on record:
  # their share goes to the common pool
  check "replay pays the cited work's share",
    l.balances.getOrDefault(commonPoolId) > 0

  # roots: same log, same root; any change, another root
  var r1, r2 = emptyRoot
  for j in log: r1 = nextRoot(r1, $j)
  for j in log: r2 = nextRoot(r2, $parseJson($j))
  check "root survives a JSON round trip", r1 == r2
  var r3 = emptyRoot
  for i, j in log:
    r3 = nextRoot(r3, if i == 1: $declarationRecord(alice.declare("2026-11-26")) else: $j)
  check "a changed record changes the root", r3 != r1

  var fresh = Ledger()
  check "the log must start with genesis", fresh.refused(declarationRecord(alice.declare("x")), first = true)
  check "genesis only once", l.refused(genesisRecord(g))
  var wrong = paperRecord(makePaper("Other", @[alice.keyId],
                          @[Citation(paperId: l.genesisDoi["10.11/genesis"])]))
  wrong["id"] = %paper.id
  check "a paper whose id does not match is refused", l.refused(wrong)
  check "unknown kind refused", l.refused(%*{"t": "dag-mint", "to": "x"})
  check "missing field refused", l.refused(%*{"t": "dag-signoff", "paperId": "x"})
  check "repeated import refused", l.refused(importRecord("10.11/genesis", "again", @["x"]))
  check "submit without sign-off refused",
    l.refused(paperRecord(makePaper("Unsigned", @[alice.keyId],
              @[Citation(paperId: paper.id)])))

# -- genesis with a funder replays to the same treasury ------------------------------
block:
  let f1 = newIdentity("0000-0002-1825-0097")
  let f2 = newIdentity("0000-0002-1694-233X")
  let g = newLedger(100, @["a@tox", "b@tox"], @[f1.keyId, f2.keyId], 300, funderQuorum = 2)
  let back = replay(@[genesisRecord(g)])
  check "funders, quorum and allocation replay", back.funders == g.funders and
    back.funderQuorum == 2 and
    back.balances.getOrDefault(treasuryId) == 300 * coinUnit and back.supply == g.supply

# -- record times: the genesis time starts the clock, time never goes backwards -----
block:
  let a = newIdentity("0000-0002-1825-0097")
  var gj = genesisRecord(newLedger(100, @[a.keyId]))
  gj["at"] = %5000
  var l = replay(@[gj])
  check "genesis time recorded", l.genesisAt == 5000 and l.now == 5000
  var d = declarationRecord(a.declare("2026-11-25"))
  d["at"] = %4000
  check "a record earlier than the last is refused", l.refused(d)
  d["at"] = %6000
  discard l.applyRecord(d, false)
  check "time advances", l.now == 6000

# -- a preprint replays, with its page and the fee to the treasury -------------------
block:
  let a = newIdentity("0000-0002-1825-0097")
  var g = newLedger(100, @[a.keyId])
  g.requireSignatures = true
  let pre = makePaper("Early", @[a.keyId], @[], content = contentHash("early"))
  var log = @[genesisRecord(g), declarationRecord(a.declare("2026-11-26")),
              signoffRecord(a.signSignoff(pre.id)), preprintRecord(pre, "abc123")]
  log[^1]["at"] = %7000
  var l = replay(log)
  check "preprint replays", l.isPreprint(pre.id) and
    l.preprints[pre.id].publication == "abc123" and l.preprints[pre.id].at == 7000 and
    l.balances[treasuryId] == preprintFee
  check "a preprint record cannot be replayed twice", l.refused(log[^1])
  var unsigned = genesisRecord(g)
  var u = replay(@[unsigned, declarationRecord(a.declare("2026-11-26"))])
  check "unsigned-off preprint refused", u.refused(preprintRecord(pre))

if fails > 0:
  echo $fails, " FAILURES"
  quit 1
echo "all ok"
