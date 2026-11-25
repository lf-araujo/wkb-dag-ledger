## wkbring.nim -- linkable ring signatures over ristretto255.
##
## A peer review must show that it came from one of the paper's reviewer
## candidates, and that no candidate reviewed twice, without saying which
## candidate wrote it. This is a bLSAG-style linkable ring signature
## (Back 2015; Noether 2016) over the ristretto255 group in libsodium:
##
## - The ring is the candidates' ring keys, `P_i = x_i G`.
## - The link tag is `I = x h`, where `h` is hashed from a /scope/ (the
##   paper's draw seed). One key gives one tag per scope: two reviews of
##   the same paper by one candidate share a tag (so the second is a
##   duplicate, and a revision round is answered under the same tag),
##   while tags for different papers cannot be linked to each other.
## - Signing closes a ring of challenges `c_{i+1} = H(prefix, L_i, R_i)`
##   with `L_i = s_i G + c_i P_i` and `R_i = s_i h + c_i I`; only a
##   holder of one `x_i` can close it.
##
## ristretto255 has prime order, so there are no small-subgroup or
## cofactor cases to handle.

import std/strutils
import wkbsodium

type
  RingPoint* = array[ristrettoBytes, byte]
  RingScalar* = array[scalarBytes, byte]

  RingSignature* = object
    tag*: RingPoint              ## the link tag I = x h
    c0*: RingScalar              ## the challenge that closes the ring
    s*: seq[RingScalar]          ## one response per ring member

  RingError* = object of CatchableError

const ringKeyPrefix* = "ristretto255:"

# -- encoding ------------------------------------------------------------------

proc hex(data: openArray[byte]): string =
  for b in data: result.add b.toHex(2).toLowerAscii

proc unhex[N: static int](s: string): array[N, byte] =
  if s.len != 2 * N:
    raise newException(RingError, "expected " & $(2 * N) & " hex digits")
  try:
    for i in 0 ..< N: result[i] = byte(parseHexInt(s[2 * i .. 2 * i + 1]))
  except ValueError:
    raise newException(RingError, "not hex: " & s)

proc ringKeyId*(p: RingPoint): string = ringKeyPrefix & hex(p)

proc parseRingKey*(s: string): RingPoint =
  ## A ring key id back to its point; raises RingError if it is not one.
  if not s.startsWith(ringKeyPrefix):
    raise newException(RingError, "not a ring key: " & s)
  result = unhex[ristrettoBytes](s[ringKeyPrefix.len .. ^1])
  ensureSodium()
  if crypto_core_ristretto255_is_valid_point(addr result[0]) != 1:
    raise newException(RingError, "not a ristretto255 point: " & s)

proc scalarHex*(x: RingScalar): string = hex(x)

proc parseScalar*(s: string): RingScalar = unhex[scalarBytes](s)

proc tagId*(sig: RingSignature): string =
  ## The link tag as text: the reviewer's pseudonym for this scope.
  "link:" & hex(sig.tag)

proc encode*(sig: RingSignature): string =
  ## "<tag>.<c0>.<s_0>,<s_1>,...", all hex.
  result = hex(sig.tag) & "." & hex(sig.c0) & "."
  for i, x in sig.s:
    if i > 0: result.add ","
    result.add hex(x)

proc decodeRingSignature*(text: string): RingSignature =
  let parts = text.split(".")
  if parts.len != 3:
    raise newException(RingError, "malformed ring signature")
  result.tag = unhex[ristrettoBytes](parts[0])
  result.c0 = unhex[scalarBytes](parts[1])
  for x in parts[2].split(","):
    result.s.add unhex[scalarBytes](x)

# -- group operations ----------------------------------------------------------

proc blake(data: string): array[ristrettoHashBytes, byte] =
  if crypto_generichash(addr result[0], csize_t(ristrettoHashBytes), data.bytesPtr,
                        data.len.culonglong, nil, 0) != 0:
    raise newException(RingError, "hash failed")

proc hashToScalar(data: string): RingScalar =
  var h = blake(data)
  crypto_core_ristretto255_scalar_reduce(addr result[0], addr h[0])

proc hashToPoint(data: string): RingPoint =
  var h = blake(data)
  if crypto_core_ristretto255_from_hash(addr result[0], addr h[0]) != 0:
    raise newException(RingError, "hash to point failed")

proc mul(n: RingScalar; p: RingPoint): RingPoint =
  var n = n
  var p = p
  if crypto_scalarmult_ristretto255(addr result[0], addr n[0], addr p[0]) != 0:
    raise newException(RingError, "degenerate scalar multiplication")

proc mulBase(n: RingScalar): RingPoint =
  var n = n
  if crypto_scalarmult_ristretto255_base(addr result[0], addr n[0]) != 0:
    raise newException(RingError, "zero scalar")

proc `+`(p, q: RingPoint): RingPoint =
  var p = p
  var q = q
  if crypto_core_ristretto255_add(addr result[0], addr p[0], addr q[0]) != 0:
    raise newException(RingError, "invalid point")

proc `*`(x, y: RingScalar): RingScalar =
  var x = x
  var y = y
  crypto_core_ristretto255_scalar_mul(addr result[0], addr x[0], addr y[0])

proc `-`(x, y: RingScalar): RingScalar =
  var x = x
  var y = y
  crypto_core_ristretto255_scalar_sub(addr result[0], addr x[0], addr y[0])

proc randomScalar(): RingScalar =
  crypto_core_ristretto255_scalar_random(addr result[0])

proc str(data: openArray[byte]): string =
  result = newString(data.len)
  for i, b in data: result[i] = char(b)

# -- keys ----------------------------------------------------------------------

proc newRingKey*(): tuple[secret: RingScalar; public: RingPoint] =
  ## A fresh ring key pair.
  ensureSodium()
  result.secret = randomScalar()
  result.public = mulBase(result.secret)

proc ringPublic*(secret: RingScalar): RingPoint =
  ensureSodium()
  mulBase(secret)

# -- sign and verify -----------------------------------------------------------

proc linkBase(scope: string): RingPoint =
  hashToPoint("wkb-dag link\n" & scope)

proc ringPrefix(ring: openArray[RingPoint]; scope, message: string; tag: RingPoint): string =
  ## Everything the challenges commit to, hashed once.
  var text = "wkb-dag ring\nscope " & scope & "\nmessage " & $message.len & ":" &
             message & "\ntag " & str(tag) & "\nring " & $ring.len & "\n"
  for p in ring: text.add str(p)
  str(blake(text))

proc challenge(prefix: string; L, R: RingPoint): RingScalar =
  hashToScalar(prefix & str(L) & str(R))

proc ringSign*(secret: RingScalar; ring: openArray[RingPoint]; scope, message: string): RingSignature =
  ## Sign `message` as one (unnamed) member of `ring`; the secret's public
  ## key must be in the ring. The tag is linked to `scope`.
  ensureSodium()
  let n = ring.len
  let mine = mulBase(secret)
  var pi = -1
  for i, p in ring:
    if p == mine: pi = i; break
  if pi < 0:
    raise newException(RingError, "this key is not in the ring")
  let h = linkBase(scope)
  result.tag = mul(secret, h)
  result.s = newSeq[RingScalar](n)
  let prefix = ringPrefix(ring, scope, message, result.tag)
  var c = newSeq[RingScalar](n)
  let alpha = randomScalar()
  c[(pi + 1) mod n] = challenge(prefix, mulBase(alpha), mul(alpha, h))
  var i = (pi + 1) mod n
  while i != pi:
    result.s[i] = randomScalar()
    let L = mulBase(result.s[i]) + mul(c[i], ring[i])
    let R = mul(result.s[i], h) + mul(c[i], result.tag)
    c[(i + 1) mod n] = challenge(prefix, L, R)
    i = (i + 1) mod n
  result.s[pi] = alpha - c[pi] * secret
  result.c0 = c[0]

proc ringVerify*(ring: openArray[RingPoint]; scope, message: string;
                 sig: RingSignature): bool =
  ## True if `sig` is a signature on `message` by some member of `ring`,
  ## with its tag linked to `scope`.
  ensureSodium()
  if ring.len == 0 or sig.s.len != ring.len: return false
  var tag = sig.tag
  if crypto_core_ristretto255_is_valid_point(addr tag[0]) != 1: return false
  if sig.tag == default(RingPoint): return false
  try:
    let h = linkBase(scope)
    let prefix = ringPrefix(ring, scope, message, sig.tag)
    var c = sig.c0
    for i in 0 ..< ring.len:
      let L = mulBase(sig.s[i]) + mul(c, ring[i])
      let R = mul(sig.s[i], h) + mul(c, sig.tag)
      c = challenge(prefix, L, R)
    c == sig.c0
  except RingError:
    false

# -- claiming a pseudonym (after publication) --------------------------------------
# A reviewer reveals that a link tag is theirs with a Chaum-Pedersen proof:
# the same secret x gives both their declared ring key P = x G and the tag
# I = x h(scope). Nobody without x can make it; it reveals nothing more.

proc parseTag*(tagText: string): RingPoint =
  ## "link:<hex>" (a review's reviewer id) back to the tag point.
  let hexPart = if tagText.startsWith("link:"): tagText[5 .. ^1] else: tagText
  result = unhex[ristrettoBytes](hexPart)
  ensureSodium()
  if crypto_core_ristretto255_is_valid_point(addr result[0]) != 1:
    raise newException(RingError, "not a link tag: " & tagText)

proc dleqChallenge(scope, context: string; P, I, A, B: RingPoint): RingScalar =
  hashToScalar("wkb-dag claim\nscope " & scope & "\ncontext " & context & "\n" &
               str(P) & str(I) & str(A) & str(B))

proc proveTag*(secret: RingScalar; scope, context: string): string =
  ## Proof that the tag of `secret` in `scope` belongs to its ring key,
  ## bound to `context` (what is being claimed). Hex "c.s".
  ensureSodium()
  let h = linkBase(scope)
  let P = mulBase(secret)
  let I = mul(secret, h)
  let r = randomScalar()
  let c = dleqChallenge(scope, context, P, I, mulBase(r), mul(r, h))
  let s = r - c * secret
  hex(c) & "." & hex(s)

proc verifyTag*(ringKey, tag: RingPoint; scope, context, proof: string): bool =
  ## True if `proof` shows `tag` (in `scope`) comes from `ringKey`'s secret.
  ensureSodium()
  let parts = proof.split('.')
  if parts.len != 2: return false
  try:
    let c = unhex[scalarBytes](parts[0])
    let s = unhex[scalarBytes](parts[1])
    let h = linkBase(scope)
    let A = mulBase(s) + mul(c, ringKey)
    let B = mul(s, h) + mul(c, tag)
    dleqChallenge(scope, context, ringKey, tag, A, B) == c
  except RingError:
    false
