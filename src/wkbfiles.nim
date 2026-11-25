## wkbfiles.nim -- files of any size on the archive peers, optionally encrypted.
##
## A file is stored as chunks of at most `chunkSize` bytes, each a blob
## addressed by its BLAKE2b-256, plus a /manifest/ blob listing them:
##
##   {"t": "wkb-file", "size": <bytes>, "encrypted": <bool>,
##    "chunks": ["<hash>", ...]}
##
## The manifest's hash is the file's address. Every chunk is checked
## against its hash on the way back, and the manifest against the address,
## so an archive cannot swap any part. Chunks an archive already has are
## not sent again. Neither side ever holds more than one chunk in memory
## when working from a path.
##
## With a key, each chunk is encrypted (XChaCha20-Poly1305, a random nonce
## per chunk, the chunk's position as associated data, so chunks cannot be
## reordered). The key never goes to an archive: it travels inside a sealed
## message to whoever may read the file. A plain file (no key) can be read
## by anyone who knows its address.

import std/[json, os, strutils]
import wkbsodium, wkbrecords, wkbarchiveclient

const
  chunkSize* = 8 * 1024 * 1024
  manifestKind = "wkb-file"
  filePrefix* = "wkb:"           ## how a file is cited: "wkb:<address>"

type
  FileError* = object of CatchableError

  StoredFile* = object
    address*: string             ## the manifest's hash
    size*: int
    archives*: seq[string]       ## archives that hold every part

# -- keys and chunk encryption -------------------------------------------------

proc newFileKey*(): string =
  ## A fresh random key, hex (64 digits).
  ensureSodium()
  var k: array[aeadKeyBytes, byte]
  randombytes_buf(addr k[0], csize_t(aeadKeyBytes))
  for b in k: result.add b.toHex(2).toLowerAscii

proc keyBytes(key: string): array[aeadKeyBytes, byte] =
  if key.len != 2 * aeadKeyBytes:
    raise newException(FileError, "a file key is " & $(2 * aeadKeyBytes) & " hex digits")
  try:
    for i in 0 ..< aeadKeyBytes: result[i] = byte(parseHexInt(key[2 * i .. 2 * i + 1]))
  except ValueError:
    raise newException(FileError, "a file key is hex")

proc chunkAd(index: int): string = "wkb-file chunk " & $index

proc encryptChunk(key: string; index: int; plain: string): string =
  ## nonce || ciphertext+tag
  var k = keyBytes(key)
  var nonce: array[aeadNonceBytes, byte]
  randombytes_buf(addr nonce[0], csize_t(aeadNonceBytes))
  let ad = chunkAd(index)
  var sealed = newString(plain.len + aeadTagBytes)
  var outLen: culonglong
  if crypto_aead_xchacha20poly1305_ietf_encrypt(cast[ptr byte](addr sealed[0]), addr outLen,
      plain.bytesPtr, plain.len.culonglong, ad.bytesPtr, ad.len.culonglong,
      nil, addr nonce[0], addr k[0]) != 0:
    raise newException(FileError, "encryption failed")
  result = newString(aeadNonceBytes)
  for i in 0 ..< aeadNonceBytes: result[i] = char(nonce[i])
  result.add sealed[0 ..< int(outLen)]

proc decryptChunk(key: string; index: int; stored: string): string =
  if stored.len < aeadNonceBytes + aeadTagBytes:
    raise newException(FileError, "chunk too short")
  var k = keyBytes(key)
  var nonce: array[aeadNonceBytes, byte]
  for i in 0 ..< aeadNonceBytes: nonce[i] = byte(stored[i])
  let c = stored[aeadNonceBytes .. ^1]
  let ad = chunkAd(index)
  result = newString(c.len - aeadTagBytes)
  var outLen: culonglong
  if crypto_aead_xchacha20poly1305_ietf_decrypt(result.bytesPtr, addr outLen, nil,
      c.bytesPtr, c.len.culonglong, ad.bytesPtr, ad.len.culonglong,
      addr nonce[0], addr k[0]) != 0:
    raise newException(FileError, "cannot decrypt: wrong key, or the file was altered")
  result.setLen int(outLen)

# -- storing -------------------------------------------------------------------

type ChunkWriter = object
  archives: seq[string]
  ok: seq[bool]                  ## per archive: every part so far stored
  errors: seq[string]
  hashes: seq[string]
  size: int
  key: string

proc put(w: var ChunkWriter; plain: string) =
  let index = w.hashes.len
  let stored = if w.key.len > 0: encryptChunk(w.key, index, plain) else: plain
  let h = blake2b256(stored)
  for i, url in w.archives:
    if not w.ok[i]: continue
    try:
      if not hasBlob(url, h): discard putBlob(url, stored)
    except ArchiveError as e:
      w.ok[i] = false
      w.errors.add e.msg
  w.hashes.add h
  w.size += plain.len

proc finish(w: var ChunkWriter): StoredFile =
  let manifest = $(%*{"t": manifestKind, "size": w.size, "encrypted": w.key.len > 0,
                      "chunks": w.hashes})
  result.address = blake2b256(manifest)
  result.size = w.size
  for i, url in w.archives:
    if not w.ok[i]: continue
    try:
      discard putBlob(url, manifest)
      result.archives.add url
    except ArchiveError as e:
      w.errors.add e.msg
  if result.archives.len == 0:
    raise newException(FileError, "no archive stored the file: " & w.errors.join("; "))

proc newWriter(archives: seq[string]; key: string): ChunkWriter =
  if archives.len == 0: raise newException(FileError, "no archives")
  if key.len > 0: discard keyBytes(key)
  ensureSodium()
  result = ChunkWriter(archives: archives, ok: newSeq[bool](archives.len), key: key)
  for x in result.ok.mitems: x = true

proc storeFile*(archives: seq[string]; path: string; key = ""): StoredFile =
  ## Store the file at `path` on every archive that will take it, a chunk
  ## at a time; encrypted when `key` is given. Raises FileError if no
  ## archive stored all of it.
  var w = newWriter(archives, key)
  let f = open(path, fmRead)
  defer: f.close()
  var buf = newString(chunkSize)
  while true:
    let n = f.readBuffer(addr buf[0], chunkSize)
    if n <= 0: break
    w.put(buf[0 ..< n])
    if n < chunkSize: break
  w.finish()

proc storeData*(archives: seq[string]; data: string; key = ""): StoredFile =
  ## As `storeFile`, from memory.
  var w = newWriter(archives, key)
  var at = 0
  while at < data.len:
    let n = min(chunkSize, data.len - at)
    w.put(data[at ..< at + n])
    at += n
  w.finish()

# -- fetching ------------------------------------------------------------------

proc readManifest(url, address: string): tuple[size: int; encrypted: bool;
                                               chunks: seq[string]] =
  let text = getBlob(url, address)       # checked against the address
  try:
    let j = parseJson(text)
    if j["t"].getStr != manifestKind: raise newException(FileError, "not a file manifest")
    result.size = j["size"].getInt
    result.encrypted = j["encrypted"].getBool
    for c in j["chunks"]: result.chunks.add c.getStr
  except JsonParsingError, KeyError:
    raise newException(FileError, "malformed file manifest")

proc fetchTo(archives: seq[string]; address, key: string;
             sink: proc(part: string)): int =
  ## Stream the file's plain chunks to `sink` from the first archive that
  ## has all of it; returns the size.
  var errors: seq[string]
  for url in archives:
    try:
      let m = readManifest(url, address)
      if m.encrypted and key.len == 0:
        raise newException(FileError, "the file is encrypted and no key was given")
      var total = 0
      for i, h in m.chunks:
        let stored = getBlob(url, h)
        let plain = if m.encrypted: decryptChunk(key, i, stored) else: stored
        total += plain.len
        sink(plain)
      if total != m.size: raise newException(FileError, "file is truncated")
      return total
    except ArchiveError as e:
      errors.add e.msg            # try the next archive
  raise newException(FileError, "no archive could give the file: " & errors.join("; "))

proc fetchFile*(archives: seq[string]; address, dest: string; key = "") =
  ## Fetch a stored file into `dest` (written to a temporary name first, so
  ## `dest` only appears complete). Raises FileError.
  let tmp = dest & ".part"
  createDir(dest.parentDir)
  let f = open(tmp, fmWrite)
  try:
    discard fetchTo(archives, address, key, proc(part: string) =
      if part.len > 0: f.write(part))
  except CatchableError:
    f.close()
    removeFile(tmp)
    raise
  f.close()
  moveFile(tmp, dest)

proc fetchData*(archives: seq[string]; address: string; key = ""): string =
  ## A stored file, into memory (for small files).
  var data = ""
  discard fetchTo(archives, address, key, proc(part: string) = data.add part)
  data

proc parseCitation*(s: string): string =
  ## "wkb:<address>" (or a bare address) to the address; "" if not one.
  let a = if s.startsWith(filePrefix): s[filePrefix.len .. ^1] else: s
  if a.len == 64 and a.allCharsInSet(HexDigits): a.toLowerAscii else: ""
