## Co-author mail: signed envelopes (no network).
##   nim c -r --hints:off --path:src tests/test_mail.nim

import std/[json, strutils]
import wkbidentity, wkbmail

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

proc refused(text: string): bool =
  try:
    discard openEnvelope(text)
    false
  except IdentityError:
    true

block:
  let author = newIdentity("0000-0002-1825-0097")
  let mallory = newIdentity("0000-0002-1694-233X")
  let m = CoauthorMessage(kind: mkRequest, orcid: author.orcid, name: "A. Author",
                          id: requestId("ABC123", 2), paperId: "ABC123",
                          title: "Draft", round: 2, due: "2026-12-01",
                          docxRef: "ab".repeat(32), docxKey: "cd".repeat(32),
                          org: "#+TITLE: Draft\n", thread: "a1b2c3")
  let text = envelope(author, m)
  let back = openEnvelope(text)
  check "round trip", back.id == "ABC123-r2" and back.round == 2 and back.title == "Draft"
  check "the paper's thread survives", back.thread == "a1b2c3"
  check "Word copy reference survives", back.docxRef == m.docxRef and back.docxKey == m.docxKey
  check "sender is the verified key", back.sender == author.keyId
  check "seals and opens", openEnvelope(mallory.open(seal(mallory.keyId, text))).id == m.id

  var forged = parseJson(text)
  forged["from"] = %mallory.keyId
  check "claimed sender must have signed", refused($forged)
  var altered = parseJson(text)
  altered["body"] = %altered["body"].getStr.replace("Draft", "Final")
  check "altered body refused", refused($altered)
  check "garbage refused", refused("not json")
  let bad = CoauthorMessage(kind: mkReply, id: "../../etc", paperId: "x")
  check "unsafe request id refused", refused(envelope(author, bad))

if fails > 0:
  echo $fails, " FAILURES"
  quit 1
echo "all ok"
