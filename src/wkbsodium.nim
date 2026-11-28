## wkbsodium.nim -- the few libsodium functions the DAG uses.
##
## Loaded at run time (`dynlib`), so building needs no headers: Linux and the
## BSDs use the system libsodium, macOS and Windows ship the library next to
## the program. With -d:sodiumStatic it is linked in instead (the program
## links libsodium.a itself). Only what is used is bound: Ed25519 signatures, sealed boxes,
## BLAKE2b, the ristretto255 group for the ring signatures (`wkbring`), and
## XChaCha20-Poly1305 for encrypted files (`wkbfiles`).

when defined(windows):
  const sodiumLib = "libsodium(|-26|-23).dll"
elif defined(macosx):
  const sodiumLib = "libsodium(|.26|.23).dylib"
else:
  const sodiumLib = "libsodium.so(|.26|.23)"

const
  signPublicKeyBytes* = 32
  signSecretKeyBytes* = 64
  signBytes* = 64
  boxPublicKeyBytes* = 32
  boxSecretKeyBytes* = 32
  sealBytes* = 48               ## overhead of crypto_box_seal
  ristrettoBytes* = 32          ## a ristretto255 point (encoded)
  scalarBytes* = 32             ## a ristretto255 scalar
  ristrettoHashBytes* = 64      ## input to from_hash / scalar_reduce
  aeadKeyBytes* = 32            ## XChaCha20-Poly1305 key
  aeadNonceBytes* = 24
  aeadTagBytes* = 16
  pwhashSaltBytes* = 16
  pwhashOpsInteractive* = 2'u64          ## crypto_pwhash_argon2id interactive
  pwhashMemInteractive* = 67108864       ## 64 MiB
  pwhashAlgArgon2id13* = 2'i32

when defined(sodiumStatic):
  # linked in (a program that carries its own libsodium.a, as wkbnode does
  # for c-toxcore): nothing to find on the machine at run time
  {.push cdecl.}
else:
  {.push dynlib: sodiumLib, cdecl.}
proc sodium_init*(): cint {.importc.}
proc crypto_sign_keypair*(pk, sk: ptr byte): cint {.importc.}
proc crypto_sign_detached*(sig: ptr byte; siglen: ptr culonglong;
                           m: ptr byte; mlen: culonglong; sk: ptr byte): cint {.importc.}
proc crypto_sign_verify_detached*(sig: ptr byte; m: ptr byte; mlen: culonglong;
                                  pk: ptr byte): cint {.importc.}
proc crypto_sign_ed25519_pk_to_curve25519*(curvePk, edPk: ptr byte): cint {.importc.}
proc crypto_sign_ed25519_sk_to_curve25519*(curveSk, edSk: ptr byte): cint {.importc.}
proc crypto_box_seal*(c: ptr byte; m: ptr byte; mlen: culonglong; pk: ptr byte): cint {.importc.}
proc crypto_box_seal_open*(m: ptr byte; c: ptr byte; clen: culonglong;
                           pk, sk: ptr byte): cint {.importc.}
proc crypto_generichash*(output: ptr byte; outlen: csize_t; input: ptr byte;
                         inlen: culonglong; key: ptr byte; keylen: csize_t): cint {.importc.}
proc crypto_core_ristretto255_is_valid_point*(p: ptr byte): cint {.importc.}
proc crypto_core_ristretto255_add*(r, p, q: ptr byte): cint {.importc.}
proc crypto_core_ristretto255_from_hash*(p, r: ptr byte): cint {.importc.}
proc crypto_core_ristretto255_scalar_random*(r: ptr byte) {.importc.}
proc crypto_core_ristretto255_scalar_reduce*(r, s: ptr byte) {.importc.}
proc crypto_core_ristretto255_scalar_mul*(z, x, y: ptr byte) {.importc.}
proc crypto_core_ristretto255_scalar_sub*(z, x, y: ptr byte) {.importc.}
proc crypto_scalarmult_ristretto255*(q, n, p: ptr byte): cint {.importc.}
proc crypto_scalarmult_ristretto255_base*(q, n: ptr byte): cint {.importc.}
proc randombytes_buf*(buf: pointer; size: csize_t) {.importc.}
proc crypto_pwhash*(output: ptr byte; outlen: culonglong; passwd: cstring;
                    passwdlen: culonglong; salt: ptr byte; opslimit: culonglong;
                    memlimit: csize_t; alg: cint): cint {.importc.}
proc crypto_aead_xchacha20poly1305_ietf_encrypt*(c: ptr byte; clen: ptr culonglong;
    m: ptr byte; mlen: culonglong; ad: ptr byte; adlen: culonglong;
    nsec: ptr byte; npub, k: ptr byte): cint {.importc.}
proc crypto_aead_xchacha20poly1305_ietf_decrypt*(m: ptr byte; mlen: ptr culonglong;
    nsec: ptr byte; c: ptr byte; clen: culonglong; ad: ptr byte; adlen: culonglong;
    npub, k: ptr byte): cint {.importc.}
{.pop.}

var initialised = false

proc ensureSodium*() =
  ## Initialise libsodium once; raises if it cannot be initialised.
  if not initialised:
    if sodium_init() < 0:
      raise newException(LibraryError, "libsodium failed to initialise")
    initialised = true

proc bytesPtr*(s: string): ptr byte =
  ## A pointer to a string's bytes (nil for an empty string).
  if s.len == 0: nil else: cast[ptr byte](unsafeAddr s[0])
