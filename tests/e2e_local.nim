## End-to-end run against live archives on this machine (not a unit test).
##   nim c -d:ssl --path:src tests/e2e_local.nim
##   wkbarchive --dir=A --port=8471 &   wkbarchive --dir=B --port=8472 --follow=http://127.0.0.1:8471 &
##   tests/e2e_local http://127.0.0.1:8471 http://127.0.0.1:8472
## Everything goes over HTTP with real keys and signatures: genesis with
## funders, declarations, sign-off, submission, reviews to acceptance, a
## withdrawal, a treasury spend by quorum, a faucet claim (refused: the
## test keys are not on any ORCID record), forwarding through the mirror,
## and the mirror's ledger agreeing with the leader's.

import std/[json, os, strutils, tables]
import wkbdag, wkbrecords, wkbarchiveclient, wkbidentity

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

proc refusedBy(url: string; j: JsonNode): string =
  try:
    discard postRecord(url, j)
    ""
  except ArchiveError as e:
    if e.refused: e.msg else: "unreachable: " & e.msg

let leader = paramStr(1)
let mirror = paramStr(2)

let alice = newIdentity("0000-0002-1825-0097")
let bob = newIdentity("0000-0002-1694-233X")
let carol = newIdentity("0000-0001-5109-3700")
let dave = newIdentity("0000-0002-9079-593X")
let f1 = newIdentity("0000-0003-1419-2405")
let f2 = newIdentity("0000-0001-6187-6610")
let newbie = newIdentity("0000-0002-7183-4569")

var g = newLedger(400, @[alice.keyId, bob.keyId, carol.keyId, dave.keyId],
                  @[f1.keyId, f2.keyId], 1000, funderQuorum = 2)
g.requireSignatures = true
echo "genesis: ", postRecord(leader, genesisRecord(g))
for p in [alice, bob, carol, dave, f1, f2, newbie]:
  discard postRecord(leader, declarationRecord(p.declare("2026-11-25")))

# the faucet: refused, the test keys are on no ORCID record
let why = refusedBy(leader, faucetClaim(newbie))
check "faucet refused for a key not on its ORCID record (" & why & ")",
  "ORCID record" in why

# the inaugural paper: sign-off, submission, three accepting reviews
let p1 = makePaper("The inaugural paper", @[alice.keyId], @[],
                   content = contentHash("whitepaper text"), print = textPrint("whitepaper text"),
                   references = @[Reference(text: "Nakamoto 2008")])
discard postRecord(leader, signoffRecord(alice.signSignoff(p1.id)))
echo "submit: ", postRecord(leader, paperRecord(p1))
for r in [bob, carol, dave]:
  echo "review: ", postRecord(leader, reviewRecord(r.signReview(p1.id, rvAccept)))
var (l, height, root) = pullLedger(leader)
check "the inaugural paper is accepted", l.isCommitted(p1.id)
check "its cited share went to the treasury",
  l.balances[treasuryId] == 1000 * coinUnit + p1.fee * 70 div 100
check "the clock runs (genesis stamped)", l.genesisAt > 0 and l.now >= l.genesisAt

# a second paper cites the first; then its author withdraws it
let p2 = makePaper("A follow-up", @[bob.keyId], @[Citation(paperId: p1.id)],
                   content = contentHash("follow-up"), print = textPrint("follow-up"))
discard postRecord(leader, signoffRecord(bob.signSignoff(p2.id)))
discard postRecord(leader, paperRecord(p2))
(l, height, root) = pullLedger(leader)
check "the fee is reserved", l.available(bob.keyId) == l.balances[bob.keyId] - p2.fee
echo "withdraw: ", postRecord(leader, withdrawRecord(bob, p2.id))
(l, height, root) = pullLedger(leader)
check "withdrawn, the reservation released", l.pending.len == 0 and
  l.available(bob.keyId) == l.balances[bob.keyId]

# the treasury: one funder is not enough, two are; posted through the mirror
let amt = 25 * coinUnit
let s1 = (f1.keyId, f1.signTransfer(treasuryId, newbie.keyId, amt, 1))
let s2 = (f2.keyId, f2.signTransfer(treasuryId, newbie.keyId, amt, 1))
check "one funder alone is refused",
  refusedBy(leader, transferRecord(treasuryId, newbie.keyId, amt, 1, [s1])).len > 0
echo "treasury (via the mirror): ",
  postRecord(mirror, transferRecord(treasuryId, newbie.keyId, amt, 1, [s1, s2]))
(l, height, root) = pullLedger(leader)
check "a quorum of funders sold coins", l.balances.getOrDefault(newbie.keyId) == amt
check "the same transfer cannot be replayed",
  refusedBy(leader, transferRecord(treasuryId, newbie.keyId, amt, 1, [s1, s2])).len > 0

# standing for the council of the next term
echo "stand: ", postRecord(leader, standRecord(alice, 1))

# the mirror agrees, record by record
let lt = state(leader)
var st = state(mirror)
for _ in 1 .. 45:                     # the mirror polls every 30 seconds
  if st.height == lt.height: break
  sleep 1000
  st = state(mirror)
check "the mirror has the leader's height and root (" & $st.height & "/" & $lt.height & ")",
  st.height == lt.height and st.root == lt.root
var supplyCheck = 0
for _, v in l.balances: supplyCheck += v
for _, v in l.held: supplyCheck += v
for _, v in l.heldReviews: supplyCheck += v
check "every coin accounted for", supplyCheck == l.supply

if fails > 0:
  echo $fails, " FAILURES"
  quit 1
echo "all ok (height ", lt.height, ", root ", lt.root[0 ..< 16], ")"
