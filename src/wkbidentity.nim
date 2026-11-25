## wkbidentity.nim -- who signs: an Ed25519 key declared against an ORCID iD.
##
## An identity is a signing key pair held by the person's own app. The public
## key is the identity on the ledger (a key id, "ed25519:<hex>"), replacing
## names and Tox IDs. A /declaration/ -- "this ORCID iD controls this key",
## signed by the key -- binds it to the person (the IDEBT declaration record).
## The same key, converted to X25519, receives sealed messages (the archives'
## co-author mailbox): anyone can encrypt to a key id, only its holder opens.
## A second, ristretto255 key signs anonymous peer reviews as one member of
## a ring (`wkbring`); the declaration names it too, so the ring of a
## paper's candidates can be read off the ledger.

import std/[json, os, strutils]
import wkbsodium, wkbring
export wkbring

type
  PublicKey* = array[signPublicKeyBytes, byte]
  SecretKey = array[signSecretKeyBytes, byte]

  Identity* = object
    orcid*: string
    public*: PublicKey
    secret: SecretKey
    ringPublic*: RingPoint        ## ring key, for anonymous peer reviews
    ringSecret: RingScalar

  Declaration* = object
    ## "This ORCID iD controls this key", signed by the key.
    orcid*: string
    key*: string            ## key id ("ed25519:<hex>")
    issued*: string         ## ISO date
    ring*: string           ## ring key id ("ristretto255:<hex>"), may be ""
    sig*: string            ## hex signature over `declarationText`

  IdentityError* = object of CatchableError

const keyPrefix = "ed25519:"

# -- encoding ------------------------------------------------------------------

proc toHex(data: openArray[byte]): string =
  for b in data: result.add b.toHex(2).toLowerAscii

proc fromHex[N: static int](s: string): array[N, byte] =
  if s.len != 2 * N:
    raise newException(IdentityError, "expected " & $(2 * N) & " hex digits")
  try:
    for i in 0 ..< N: result[i] = byte(parseHexInt(s[2 * i .. 2 * i + 1]))
  except ValueError:
    raise newException(IdentityError, "not hex: " & s)

proc keyId*(pk: PublicKey): string = keyPrefix & toHex(pk)

proc keyId*(id: Identity): string = id.public.keyId

proc parseKeyId*(s: string): PublicKey =
  if not s.startsWith(keyPrefix):
    raise newException(IdentityError, "not a key id: " & s)
  fromHex[signPublicKeyBytes](s[keyPrefix.len .. ^1])

proc isKeyId*(s: string): bool =
  try:
    discard parseKeyId(s); true
  except IdentityError:
    false

# -- ORCID ---------------------------------------------------------------------

proc validOrcid*(s: string): bool =
  ## Four groups of four, the last character a check digit (ISO 7064 11,2).
  if s.len != 19 or s[4] != '-' or s[9] != '-' or s[14] != '-': return false
  let digits = s.replace("-", "")
  var total = 0
  for c in digits[0 ..< 15]:
    if c notin Digits: return false
    total = (total + (ord(c) - ord('0'))) * 2
  let check = (12 - total mod 11) mod 11
  digits[15] == (if check == 10: 'X' else: char(ord('0') + check))

proc findOrcid*(s: string): string =
  ## The first valid ORCID iD inside `s` (e.g. "Alice Smith (0000-0002-1825-0097)"),
  ## or "".
  var i = 0
  while i + 19 <= s.len:
    let candidate = s[i ..< i + 19]
    if validOrcid(candidate): return candidate
    inc i

proc defaultIdentityPath*(): string =
  ## One key per person, shared by wkbenchless and Cartouche:
  ## <data dir>/wkb-dag/identity.json.
  getDataDir() / "wkb-dag" / "identity.json"

# -- keys, signatures ----------------------------------------------------------

proc newIdentity*(orcid: string): Identity =
  ## A fresh key pair for the person with this ORCID iD.
  if not validOrcid(orcid):
    raise newException(IdentityError, "not a valid ORCID iD: " & orcid)
  ensureSodium()
  result.orcid = orcid
  if crypto_sign_keypair(addr result.public[0], addr result.secret[0]) != 0:
    raise newException(IdentityError, "key generation failed")
  (result.ringSecret, result.ringPublic) = newRingKey()

proc ringKeyId*(id: Identity): string = id.ringPublic.ringKeyId

proc sign*(id: Identity; message: string): string =
  ## Detached signature, hex.
  ensureSodium()
  var sig: array[signBytes, byte]
  if crypto_sign_detached(addr sig[0], nil, message.bytesPtr,
                          message.len.culonglong, unsafeAddr id.secret[0]) != 0:
    raise newException(IdentityError, "signing failed")
  toHex(sig)

proc verify*(key, message, signature: string): bool =
  ## True if `signature` (hex) is `key`'s signature over `message`.
  ensureSodium()
  try:
    var pk = parseKeyId(key)
    var sig = fromHex[signBytes](signature)
    crypto_sign_verify_detached(addr sig[0], message.bytesPtr,
                                message.len.culonglong, addr pk[0]) == 0
  except IdentityError:
    false

# -- declarations --------------------------------------------------------------

proc declarationText*(d: Declaration): string =
  ## The exact bytes a declaration signs (the ring line only when there is
  ## a ring key, so older declarations still verify).
  result = "wkb-dag declaration\norcid " & d.orcid & "\nkey " & d.key &
           "\nissued " & d.issued
  if d.ring.len > 0: result.add "\nring " & d.ring

proc declare*(id: Identity; issued: string): Declaration =
  result = Declaration(orcid: id.orcid, key: id.keyId, issued: issued,
                       ring: id.ringKeyId)
  result.sig = id.sign(result.declarationText)

proc valid*(d: Declaration): bool =
  if d.ring.len > 0:
    try: discard parseRingKey(d.ring)
    except RingError: return false
  validOrcid(d.orcid) and verify(d.key, d.declarationText, d.sig)

proc ringSign*(id: Identity; ring: openArray[RingPoint]; scope, message: string): RingSignature =
  ## Sign as one unnamed member of `ring` (which must hold our ring key).
  try:
    ringSign(id.ringSecret, ring, scope, message)
  except RingError as e:
    raise newException(IdentityError, e.msg)

# -- sealed messages (the co-author mailbox) -----------------------------------

proc seal*(recipient: string; plaintext: string): string =
  ## Encrypt to a key id; only its holder can open it. Bytes, not text.
  ensureSodium()
  var edPk = parseKeyId(recipient)
  var curvePk: array[boxPublicKeyBytes, byte]
  if crypto_sign_ed25519_pk_to_curve25519(addr curvePk[0], addr edPk[0]) != 0:
    raise newException(IdentityError, "cannot encrypt to this key")
  result = newString(plaintext.len + sealBytes)
  if crypto_box_seal(cast[ptr byte](addr result[0]), plaintext.bytesPtr,
                     plaintext.len.culonglong, addr curvePk[0]) != 0:
    raise newException(IdentityError, "sealing failed")

proc open*(id: Identity; sealed: string): string =
  ## Open a message sealed to this identity; raises if it was not for us
  ## or was altered.
  ensureSodium()
  if sealed.len < sealBytes:
    raise newException(IdentityError, "sealed message too short")
  var curvePk: array[boxPublicKeyBytes, byte]
  var curveSk: array[boxSecretKeyBytes, byte]
  if crypto_sign_ed25519_pk_to_curve25519(addr curvePk[0], unsafeAddr id.public[0]) != 0 or
     crypto_sign_ed25519_sk_to_curve25519(addr curveSk[0], unsafeAddr id.secret[0]) != 0:
    raise newException(IdentityError, "key conversion failed")
  result = newString(sealed.len - sealBytes)
  if crypto_box_seal_open(result.bytesPtr, sealed.bytesPtr, sealed.len.culonglong,
                          addr curvePk[0], addr curveSk[0]) != 0:
    raise newException(IdentityError, "cannot open: not for this key, or altered")

# -- storage -------------------------------------------------------------------

proc saveIdentity*(id: Identity; path: string) =
  ## Write the identity (with its secret key) readable by the owner only.
  createDir(path.parentDir)
  writeFile(path, $(%*{"orcid": id.orcid, "public": toHex(id.public),
                       "secret": toHex(id.secret),
                       "ringSecret": scalarHex(id.ringSecret)}))
  setFilePermissions(path, {fpUserRead, fpUserWrite})

proc loadIdentity*(path: string): Identity =
  ## Read an identity. One made before ring keys existed gets a ring key
  ## now, saved back to the file (re-declare it to publish the ring key).
  var addRing = false
  try:
    let j = parseFile(path)
    result.orcid = j["orcid"].getStr
    result.public = fromHex[signPublicKeyBytes](j["public"].getStr)
    result.secret = fromHex[signSecretKeyBytes](j["secret"].getStr)
    if j.hasKey("ringSecret"):
      result.ringSecret = parseScalar(j["ringSecret"].getStr)
      result.ringPublic = ringPublic(result.ringSecret)
    else:
      addRing = true
  except KeyError, JsonParsingError, IOError, OSError, RingError:
    raise newException(IdentityError, "cannot read identity " & path & ": " &
                       getCurrentExceptionMsg())
  if not validOrcid(result.orcid):
    raise newException(IdentityError, "identity has an invalid ORCID iD")
  # the pair must belong together: sign and verify a probe
  if not verify(result.keyId, "probe", result.sign("probe")):
    raise newException(IdentityError, "identity keys do not match")
  if addRing:
    (result.ringSecret, result.ringPublic) = newRingKey()
    result.saveIdentity(path)
