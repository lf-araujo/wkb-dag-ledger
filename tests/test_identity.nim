## Identities: ORCID check digits, keys, signatures, declarations, sealed
## messages, storage, and signed reviews on the ledger.
##   nim c -r --hints:off --path:src tests/test_identity.nim

import std/[os, tables]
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
  l.submit(p)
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
                     content = contentHash("draft one"))
  let v2 = makePaper("Joint Paper", @[alice.keyId, bob.keyId], cites,
                     content = contentHash("draft two"))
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

if fails > 0:
  echo $fails, " FAILURES"
  quit 1
echo "all ok"
