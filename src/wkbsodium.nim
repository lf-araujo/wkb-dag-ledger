## wkbsodium.nim -- the few libsodium functions the DAG uses.
##
## Loaded at run time (`dynlib`), so building needs no headers: Linux and the
## BSDs use the system libsodium, macOS and Windows ship the library next to
## the program. Only what is used is bound; the ristretto255 group operations
## for ring signatures come with that feature.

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
