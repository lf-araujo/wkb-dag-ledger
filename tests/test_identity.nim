## Identities: ORCID check digits, keys, signatures, declarations, sealed
## messages, storage, signed reviews and sign-offs, and ring-signed
## (anonymous) reviews on the ledger.
##   nim c -r --hints:off --path:src tests/test_identity.nim

import std/[os, tables, json, sequtils, strutils]
import wkbdag

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

# -- ORCID ---------------------------------------------------------------------
block:
  check "valid ORCID (ORCID's own example)", validOrcid("0000-0002-1825-0097")
  check "valid ORCID with X check digit", validOrcid("0000-0002-1694-233X")
  check "wrong check digit", not validOrcid("0000-0002-1825-0098")
  check "wrong shape", not validOrcid("0000000218250097")
  try:
    discard newIdentity("1234-5678")
    check "bad ORCID refused", false
  except IdentityError:
    check "bad ORCID refused", true

# -- keys and signatures --------------------------------------------------------
block:
  let alice = newIdentity("0000-0002-1825-0097")
  let mallory = newIdentity("0000-0002-1694-233X")
  check "key id shape", alice.keyId.isKeyId
  let sig = alice.sign("hello")
  check "signature verifies", verify(alice.keyId, "hello", sig)
  check "altered message fails", not verify(alice.keyId, "hellO", sig)
  check "other key fails", not verify(mallory.keyId, "hello", sig)
  check "garbage signature fails", not verify(alice.keyId, "hello", "zz")

  let d = alice.declare("2026-11-24")
  check "declaration valid", d.valid
  var forged = d
  forged.orcid = mallory.orcid
  check "declaration with swapped ORCID invalid", not forged.valid

  let sealed = seal(alice.keyId, "draft v2 comments")
  check "sealed is not plaintext", sealed != "draft v2 comments"
  check "recipient opens", alice.open(sealed) == "draft v2 comments"
  try:
    discard mallory.open(sealed)
    check "others cannot open", false
  except IdentityError:
    check "others cannot open", true

  let path = getTempDir() / "wkb-identity-test-" & $getCurrentProcessId() / "id.json"
  alice.saveIdentity(path)
  let back = loadIdentity(path)
  check "identity round-trips", back.keyId == alice.keyId and back.orcid == alice.orcid
  check "identity file is owner-only", getFilePermissions(path) == {fpUserRead, fpUserWrite}

# -- ledger: declarations and signed reviews -----------------------------------
block:
  let bob = newIdentity("0000-0002-1825-0097")
  let carol = newIdentity("0000-0002-1694-233X")
  var l = newLedger(1000, @["alice@tox", bob.keyId, carol.keyId])
  l.requireSignatures = true
  l.recordDeclaration(bob.declare("2026-11-24"))
  check "orcid of key", l.orcidOf(bob.keyId) == bob.orcid
  check "keys of orcid", l.keysOf(bob.orcid) == @[bob.keyId]
  check "author with ORCID resolves to key",
    l.resolveAuthor("Bob Builder (0000-0002-1825-0097)") == bob.keyId
  check "author without ORCID stays a name", l.resolveAuthor("Dana") == "Dana"
  check "undeclared ORCID stays as written",
    l.resolveAuthor("0000-0002-1694-233X") == "0000-0002-1694-233X"

  var forged = carol.declare("2026-11-24")
  forged.orcid = bob.orcid
  try:
    l.recordDeclaration(forged)
    check "forged declaration refused", false
  except LedgerError:
    check "forged declaration refused", true

  l.importPaper("10.6/genesis", "G6", @["elder@tox"])
  let p = makePaper("Signed Review Test", @["alice@tox"],
                    @[Citation(paperId: l.genesisDoi["10.6/genesis"])])
  # submitted before signatures are required (alice is a name and cannot
  # sign off); what this block tests is the signed reviews that follow
  l.requireSignatures = false
  l.submit(p)
  l.requireSignatures = true
  l.addReview(p.id, bob.signReview(p.id, rvAccept, "clear methods"))
  check "signed review by declared key accepted", l.pending[0].reviews.len == 1

  var tampered = carol.signReview(p.id, rvReject)
  tampered.verdict = rvAccept
  l.recordDeclaration(carol.declare("2026-11-24"))
  try:
    l.addReview(p.id, tampered)
    check "tampered review refused", false
  except LedgerError:
    check "tampered review refused", true

  try:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: "dave@tox", verdict: rvAccept))
    check "unsigned review refused", false
  except LedgerError:
    check "unsigned review refused", true

# -- co-author sign-off ----------------------------------------------------------
block:
  let alice = newIdentity("0000-0002-1825-0097")
  let bob = newIdentity("0000-0002-1694-233X")
  var l = newLedger(1000, @[alice.keyId, bob.keyId])
  l.requireSignatures = true
  l.recordDeclaration(alice.declare("2026-11-25"))
  l.recordDeclaration(bob.declare("2026-11-25"))
  l.importPaper("10.7/genesis", "G7", @["elder"])
  let cites = @[Citation(paperId: l.genesisDoi["10.7/genesis"])]

  let v1 = makePaper("Joint Paper", @[alice.keyId, bob.keyId], cites,
                     content = contentHash("draft one"), print = textPrint("draft one"))
  let v2 = makePaper("Joint Paper", @[alice.keyId, bob.keyId], cites,
                     content = contentHash("draft two"), print = textPrint("draft two"))
  check "content hash changes the id", v1.id != v2.id
  check "no content keeps the old id",
    makePaper("T", @["a"], cites).id == paperHash("T", @["a"], cites)

  l.recordSignoff(alice.signSignoff(v1.id))
  check "one author still missing", l.missingSignoffs(v1) == @[bob.keyId]
  try:
    l.submit(v1)
    check "submit without every sign-off refused", false
  except LedgerError:
    check "submit without every sign-off refused", true

  l.recordSignoff(bob.signSignoff(v2.id))
  check "a sign-off on another version does not count",
    l.missingSignoffs(v1) == @[bob.keyId]

  var forged = bob.signSignoff(v1.id)
  forged.signer = alice.keyId
  try:
    l.recordSignoff(forged)
    check "sign-off with a swapped signer refused", false
  except LedgerError:
    check "sign-off with a swapped signer refused", true

  l.recordSignoff(bob.signSignoff(v1.id))
  l.recordSignoff(bob.signSignoff(v1.id))
  check "repeated sign-off recorded once", l.signoffs[v1.id].len == 2
  l.submit(v1)
  check "submit with every sign-off", l.pending.len == 1

  let named = makePaper("Named Author", @[alice.keyId, "Dana"], cites)
  l.recordSignoff(alice.signSignoff(named.id))
  check "an author without a key can never sign", l.missingSignoffs(named) == @["Dana"]

# -- ring signatures ---------------------------------------------------------------
block:
  var keys: seq[tuple[secret: RingScalar; public: RingPoint]]
  for i in 0 ..< 5: keys.add newRingKey()
  let ring = keys.mapIt(it.public)
  let sig = ringSign(keys[2].secret, ring, "paper-A", "accept")
  check "ring signature verifies", ringVerify(ring, "paper-A", "accept", sig)
  check "altered message fails", not ringVerify(ring, "paper-A", "reject", sig)
  check "other scope fails", not ringVerify(ring, "paper-B", "accept", sig)
  check "reordered ring fails",
    not ringVerify(@[ring[1], ring[0], ring[2], ring[3], ring[4]], "paper-A", "accept", sig)
  check "encoding round-trips",
    ringVerify(ring, "paper-A", "accept", decodeRingSignature(sig.encode))
  let again = ringSign(keys[2].secret, ring, "paper-A", "reject")
  check "same key, same scope: same tag", again.tag == sig.tag
  let other = ringSign(keys[2].secret, ring, "paper-B", "accept")
  check "same key, other scope: unlinkable tag", other.tag != sig.tag
  let someoneElse = ringSign(keys[3].secret, ring, "paper-A", "accept")
  check "other key, same scope: other tag", someoneElse.tag != sig.tag
  check "single-member ring", ringVerify(@[ring[0]], "s", "m",
                                         ringSign(keys[0].secret, @[ring[0]], "s", "m"))
  let outsider = newRingKey()
  try:
    discard ringSign(outsider.secret, ring, "paper-A", "accept")
    check "key outside the ring cannot sign", false
  except RingError:
    check "key outside the ring cannot sign", true
  var forged = sig
  forged.tag = someoneElse.tag
  check "swapped tag fails", not ringVerify(ring, "paper-A", "accept", forged)

# -- anonymous reviews on the ledger ----------------------------------------------
block:
  var people: seq[Identity]
  for orcid in ["0000-0002-1825-0097", "0000-0002-1694-233X", "0000-0001-5109-3700",
                "0000-0002-9079-593X", "0000-0003-1415-9269", "0000-0001-8135-3489"]:
    people.add newIdentity(orcid)
  var l = newLedger(600, people.mapIt(it.keyId))
  l.byRule = true
  l.drawSize = 4
  l.drawMin = 4
  for p in people: l.recordDeclaration(p.declare("2026-11-25"))
  check "declaration carries the ring key", l.declarations[people[0].keyId].ring ==
                                            people[0].ringKeyId
  l.importPaper("10.10/genesis", "G10", @["elder"])
  let p = makePaper("Anonymous", @[people[0].keyId],
                    @[Citation(paperId: l.genesisDoi["10.10/genesis"])])
  l.submit(p)
  let cands = l.candidatesOf(p.id)
  check "four candidates drawn", cands.len == 4
  var reviewers: seq[Identity]
  for c in cands:
    for q in people:
      if q.keyId == c: reviewers.add q
  let r1 = l.signRingReview(reviewers[0], p.id, rvAccept, "sound")
  check "reviewer id is a link tag", r1.reviewerId.startsWith("link:")
  check "reviewer id names nobody", r1.reviewerId notin cands
  l.addReview(p.id, r1)
  check "ring review recorded", l.pending[0].reviews.len == 1
  try:
    l.addReview(p.id, l.signRingReview(reviewers[0], p.id, rvReject))
    check "second review by the same candidate refused", false
  except LedgerError:
    check "second review by the same candidate refused", true
  var tampered = l.signRingReview(reviewers[1], p.id, rvReject)
  tampered.verdict = rvAccept
  try:
    l.addReview(p.id, tampered)
    check "tampered ring review refused", false
  except LedgerError:
    check "tampered ring review refused", true
  try:
    discard l.signRingReview(people[0], p.id, rvAccept)
    check "author (not a candidate) cannot sign", false
  except LedgerError:
    check "author (not a candidate) cannot sign", true
  l.addReview(p.id, l.signRingReview(reviewers[1], p.id, rvAccept))
  l.extendDraw(p.id)                  # pool of 5 after conflicts: one more
  check "review signed before an extension still counts",
    l.pending[0].reviews.len == 2
  l.addReview(p.id, l.signRingReview(reviewers[2], p.id, rvAccept))
  var reg = l.pending[0]
  check "three anonymous accepts commit", l.readyToCommit(reg)
  let seed = reg.seed
  let tag0 = reg.reviews[0].reviewerId
  l.commit(reg)
  check "anonymous reviewers' pay is held under their pseudonyms",
    l.heldReviews.len == 3 and l.heldReviews.getOrDefault(p.id & "|" & tag0) > 0
  check "no balance under a link tag",
    toSeq(l.balances.keys).allIt(not it.startsWith("link:"))
  # after publication, the reviewer claims the pseudonym: paid, and revealed
  let before = l.balances.getOrDefault(reviewers[0].keyId)
  let stranger = people.filterIt(it.keyId notin cands)[0]
  let (fakeProof, fakeSig) = stranger.signClaim(p.id, seed, tag0)
  try:
    l.claimReview(p.id, tag0, stranger.keyId, fakeProof, fakeSig)
    check "someone else cannot claim the pseudonym", false
  except LedgerError:
    check "someone else cannot claim the pseudonym", true
  let (proof, sig) = reviewers[0].signClaim(p.id, seed, tag0)
  l.claimReview(p.id, tag0, reviewers[0].keyId, proof, sig)
  check "the claim pays the reviewer", l.balances[reviewers[0].keyId] > before
  check "and reveals who reviewed", l.revealed[p.id & "|" & tag0] == reviewers[0].keyId
  try:
    l.claimReview(p.id, tag0, reviewers[0].keyId, proof, sig)
    check "a pseudonym is claimed once", false
  except LedgerError:
    check "a pseudonym is claimed once", true

# -- an identity from before ring keys gets one on load -----------------------------
block:
  let id = newIdentity("0000-0002-1825-0097")
  let path = getTempDir() / "wkb-identity-test-" & $getCurrentProcessId() / "old.json"
  id.saveIdentity(path)
  var j = parseFile(path)
  j.delete("ringSecret")
  writeFile(path, $j)
  let loaded = loadIdentity(path)
  check "old identity: keys kept", loaded.keyId == id.keyId
  check "old identity: ring key added and saved",
    parseFile(path).hasKey("ringSecret") and loadIdentity(path).ringKeyId == loaded.ringKeyId

# -- backup, recovery code, revocation ---------------------------------------------
block:
  let alice = newIdentity("0000-0002-1825-0097")
  let code = newRecoveryCode()
  check "recovery code shape", code.len == 39 and code.count('-') == 7
  let backup = alice.backupIdentity(code)
  check "backup holds no secret in clear", "secret" notin backup
  let back = restoreIdentity(backup, code)
  check "restored key is the same", back.keyId == alice.keyId and back.ringKeyId == alice.ringKeyId
  check "restored key signs", verify(alice.keyId, "x", back.sign("x"))
  check "code typed loosely still works",
    restoreIdentity(backup, code.toLowerAscii.replace("-", " ").replace("0", "o")).keyId == alice.keyId
  try:
    discard restoreIdentity(backup, newRecoveryCode())
    check "wrong code refused", false
  except IdentityError:
    check "wrong code refused", true

  let bob = newIdentity("0000-0002-1694-233X")
  let carol = newIdentity("0000-0001-5109-3700")
  var l = newLedger(300, @[alice.keyId, bob.keyId, carol.keyId])
  l.requireSignatures = true
  for p in [alice, bob, carol]: l.recordDeclaration(p.declare("2026-11-25"))
  let r = bob.revoke("2026-11-25", "laptop stolen")
  check "revocation valid", r.valid
  var forged = r
  forged.key = carol.keyId
  try:
    l.recordRevocation(forged)
    check "revocation must be signed by the key", false
  except LedgerError:
    check "revocation must be signed by the key", true
  l.recordRevocation(r)
  check "key revoked", l.isRevoked(bob.keyId) and not l.isRevoked(carol.keyId)
  l.importPaper("10.12/genesis", "G12", @["elder"])
  let p = makePaper("After revocation", @[alice.keyId],
                    @[Citation(paperId: l.genesisDoi["10.12/genesis"])])
  l.recordSignoff(alice.signSignoff(p.id))
  l.submit(p)
  try:
    l.addReview(p.id, bob.signReview(p.id, rvAccept))
    check "revoked key cannot review", false
  except LedgerError:
    check "revoked key cannot review", true
  try:
    l.recordDeclaration(bob.declare("2026-11-26"))
    check "revoked key cannot re-declare", false
  except LedgerError:
    check "revoked key cannot re-declare", true
  try:
    l.recordSignoff(bob.signSignoff(p.id))
    check "revoked key cannot sign off", false
  except LedgerError:
    check "revoked key cannot sign off", true

if fails > 0:
  echo $fails, " FAILURES"
  quit 1
echo "all ok"
