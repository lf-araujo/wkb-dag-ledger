## wkbmail.nim -- co-author review rounds through the archives' mailbox.
##
## Co-author review is identified and private: the author sends each
## co-author a copy (the Word file from otd-export, and the org text), the
## co-author edits it in CriticMarkup and sends it back, signing off or not.
## Messages travel through the archive peers' mailbox, sealed to the
## recipient's key so the archive cannot read them. A sealed box does not
## say who sealed it, so every message is also signed by its sender, and a
## message whose signature does not verify is dropped.
##
## The Word copy does not travel in the message: it is stored on the
## archives as an encrypted file (`wkbfiles`, a fresh key per round or
## reply), and the message carries its address and key. A round's copy is
## stored once for all co-authors, and its size is not limited by the mail.
##
## A request's id is "<paper id>-r<round>": the paper id of the version
## sent, which is what a co-author signs off.

import std/[json, strutils]
import wkbidentity, wkbarchiveclient

type
  MailKind* = enum
    mkRequest = "coauthor-review"   ## author -> co-author
    mkReply = "coauthor-reply"      ## co-author -> author

  CoauthorMessage* = object
    kind*: MailKind
    sender*: string        ## key id of the sender (verified)
    orcid*: string         ## sender's ORCID iD, as they state it
    name*: string          ## sender's name, as they state it
    id*: string            ## request id: "<paper id>-r<round>"
    paperId*: string       ## the version sent (a sign-off names it)
    title*: string
    round*: int
    update*: int           ## request: 0 for the round as sent, then 1, 2, ...
                           ## for merged versions with others' comments
    due*: string           ## ISO date, optional
    signoff*: bool         ## reply: the co-author signs off this version
    docxRef*: string       ## Word copy: its address on the archives, or ""
    docxKey*: string       ## ... and the key it is encrypted with
    org*: string           ## org text, may be empty
    thread*: string        ## request: the same for every round of one paper
                           ## (so the co-author sees one paper, not one per round)

  MailRef* = tuple[archive, msgId: string]

proc requestId*(paperId: string; round: int): string =
  paperId & "-r" & $round

proc bodyJson(m: CoauthorMessage): JsonNode =
  %*{"kind": $m.kind, "orcid": m.orcid, "name": m.name, "id": m.id,
     "paperId": m.paperId, "title": m.title, "round": m.round, "update": m.update, "due": m.due,
     "signoff": m.signoff, "docxRef": m.docxRef, "docxKey": m.docxKey,
     "org": m.org, "thread": m.thread}

proc envelope*(id: Identity; m: CoauthorMessage): string =
  ## The signed message, as text (to be sealed to the recipient).
  let body = $bodyJson(m)
  $(%*{"from": id.keyId, "body": body, "sig": id.sign(body)})

proc openEnvelope*(text: string): CoauthorMessage =
  ## Parse and check a message; raises IdentityError if it is malformed or
  ## its signature does not verify.
  try:
    let env = parseJson(text)
    let sender = env["from"].getStr
    let body = env["body"].getStr
    if not verify(sender, body, env["sig"].getStr):
      raise newException(IdentityError, "message signature does not verify")
    let b = parseJson(body)
    result = CoauthorMessage(kind: parseEnum[MailKind](b["kind"].getStr),
      sender: sender, orcid: b{"orcid"}.getStr, name: b{"name"}.getStr,
      id: b["id"].getStr, paperId: b["paperId"].getStr, title: b{"title"}.getStr,
      round: b{"round"}.getInt, update: b{"update"}.getInt, due: b{"due"}.getStr, signoff: b{"signoff"}.getBool,
      docxRef: b{"docxRef"}.getStr, docxKey: b{"docxKey"}.getStr,
      org: b{"org"}.getStr, thread: b{"thread"}.getStr)
  except JsonParsingError, KeyError, ValueError:
    raise newException(IdentityError, "malformed message: " & getCurrentExceptionMsg())
  if result.id.len == 0 or not result.id.allCharsInSet(HexDigits + {'-', 'r'}):
    raise newException(IdentityError, "bad request id")

proc sendMessage*(archives: seq[string]; id: Identity; recipient: string;
                  m: CoauthorMessage): seq[string] =
  ## Leave the message for `recipient` on every archive; returns the
  ## archives that took it (raises ArchiveError if none did).
  let text = envelope(id, m)
  var errors: seq[string]
  for url in archives:
    try:
      discard sendMail(url, recipient, text)
      result.add url
    except ArchiveError as e:
      errors.add e.msg
  if result.len == 0:
    raise newException(ArchiveError, "no archive took the message: " & errors.join("; "))

type
  Collected* = object
    message*: CoauthorMessage
    refs*: seq[MailRef]    ## every copy of it (one per archive), to delete

proc collectMessages*(archives: seq[string]; id: Identity):
    tuple[items: seq[Collected]; junk: seq[MailRef]; problems: seq[string]] =
  ## Every message waiting for us, verified, without repeats (the same
  ## message left on several archives is one item with several refs; a
  ## newer version -- a merged update of a request -- is an item of its own).
  ## Delete an item's refs once it is safely stored; `junk` holds entries
  ## that did not open or verify.
  for url in archives:
    var ids: seq[string]
    try:
      ids = listMail(url, id)
    except ArchiveError as e:
      result.problems.add e.msg
      continue
    for msgId in ids:
      try:
        let m = openEnvelope(readMail(url, id, msgId))
        var seen = false
        for it in result.items.mitems:
          # the same message on several archives -- not a newer version of
          # it (a merged update keeps the request's kind, id and sender)
          if it.message.kind == m.kind and it.message.id == m.id and
             it.message.sender == m.sender and it.message.update == m.update and
             it.message.signoff == m.signoff:
            it.refs.add (url, msgId)
            seen = true
        if not seen: result.items.add Collected(message: m, refs: @[(url, msgId)])
      except IdentityError as e:
        result.junk.add (url, msgId)
        result.problems.add url & ": dropped a message (" & e.msg & ")"
      except ArchiveError as e:
        result.problems.add e.msg

proc deleteMessages*(id: Identity; refs: openArray[MailRef]) =
  ## Remove read messages from the archives (best effort).
  for (url, msgId) in refs:
    try: deleteMail(url, id, msgId)
    except ArchiveError: discard
