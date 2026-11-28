## wkbprint.nim -- a paper's text fingerprint, to tell the same paper again.
##
## A paper's id hashes its text, so changing one word gives a new id (and a
## new draw). The fingerprint does not: it is a MinHash of the text's
## three-word sequences (shingles), `printSlots` minimum hash values, each
## under its own mixing of the shingle hashes. Two texts share about as
## many slots as the fraction of shingles they share (the Jaccard index),
## whatever their titles or author lists. It holds only hashes, no words.
## The ledger compares fingerprints to route a lookalike of a declined or
## withdrawn paper back to that paper's draw (see wkbdag `closedLike`).

import std/strutils

const
  printSlots* = 64                  ## values in a fingerprint
  printHexLen* = printSlots * 8     ## its length as hex

proc words(text: string): seq[string] =
  ## Lowercase runs of letters and digits (any non-ASCII byte counts as a
  ## letter, so accented words stay whole); everything else separates.
  var w = ""
  for c in text:
    if c.isAlphaNumeric or ord(c) >= 0x80: w.add c.toLowerAscii
    elif w.len > 0: (result.add w; w = "")
  if w.len > 0: result.add w

proc fnv1a(s: string): uint64 =
  result = 0xcbf29ce484222325'u64
  for c in s:
    result = (result xor uint64(ord(c))) * 0x100000001b3'u64

proc mix(x: uint64): uint64 =
  ## splitmix64's finalizer: every input bit reaches every output bit.
  var z = x
  z = (z xor (z shr 30)) * 0xbf58476d1ce4e5b9'u64
  z = (z xor (z shr 27)) * 0x94d049bb133111eb'u64
  z xor (z shr 31)

proc textPrint*(text: string): string =
  ## The fingerprint of `text` as hex ("" for a text with no words).
  let w = words(text)
  if w.len == 0: return ""
  var mins = newSeq[uint32](printSlots)
  for k in 0 ..< printSlots: mins[k] = high(uint32)
  let n = max(1, w.len - 2)
  for i in 0 ..< n:
    let h = fnv1a(w[i .. min(w.high, i + 2)].join(" "))
    for k in 0 ..< printSlots:
      let v = uint32(mix(h xor (uint64(k + 1) * 0x9e3779b97f4a7c15'u64)) shr 32)
      if v < mins[k]: mins[k] = v
  for v in mins: result.add toHex(v, 8).toLowerAscii

proc validPrint*(p: string): bool =
  p.len == printHexLen and p.allCharsInSet(HexDigits)

proc similarity*(a, b: string): float =
  ## About the fraction of shingles the two texts share (0 when either
  ## fingerprint is missing or malformed).
  if not a.validPrint or not b.validPrint: return 0.0
  var same = 0
  for k in 0 ..< printSlots:
    if a[k * 8 ..< k * 8 + 8] == b[k * 8 ..< k * 8 + 8]: inc same
  same / printSlots
