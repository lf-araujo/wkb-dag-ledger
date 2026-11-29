## wkbqueries.nim -- the answers an archive (or a local node) gives about a ledger.
##
## The archive's HTTP API (`wkbarchive`) and the local node of wkb-dag-tox
## answer the same questions from a ledger they hold: these build the JSON
## of each answer, so both say the same thing in the same shape. `height`
## and `root` are whatever the caller counts as its position (an archive's
## log, a node's final records).

import std/[json, sequtils, strutils, tables]
import wkbdag, wkbrecords

proc stateJson*(l: Ledger; height: int; root: string): JsonNode =
  %*{"height": height, "root": root, "papers": l.papers.len, "pending": l.pending.len,
     "preprints": l.preprints.len, "reviewed": l.hasReviewedPaper}

proc candidaciesJson*(l: Ledger; key: string; height: int; root: string): JsonNode =
  ## The pending papers `key` is a reviewer candidate for, with the seed and
  ## ring a light peer needs to sign its review anonymously.
  var papers = newJArray()
  for reg in l.pending:
    if key in reg.candidates:
      var entry = paperRecord(reg.paper, reg.extensions)
      entry["seed"] = %reg.seed
      entry["height"] = %reg.height
      entry["candidates"] = %reg.candidates
      entry["revision"] = %reg.revision
      entry["due"] = %reg.reviewDue(l)
      entry["byField"] = %reg.byField
      entry["warnings"] = %l.citationWarnings(reg.paper)
      entry["response"] = %(if reg.responses.len > 0: reg.responses[^1] else: "")
      var ring: seq[string]
      for p in l.ringOf(reg, reg.candidates.len): ring.add p.ringKeyId
      entry["ring"] = %ring
      papers.add entry
  %*{"height": height, "root": root, "papers": papers}

proc reviewsJson*(l: Ledger; pid: string; reviews: seq[JsonNode]): JsonNode =
  ## A paper's reviews (`reviews`: its review records, from wherever the
  ## caller keeps them), whether it is committed, when its window closes,
  ## and, once reviewers have claimed their pseudonyms, who they are.
  var revealed = newJObject()
  for slot, key in l.revealed:
    let bar = slot.find('|')
    if bar > 0 and slot[0 ..< bar] == pid:
      revealed[slot[bar + 1 .. ^1]] = %*{"key": key, "orcid": l.orcidOf(key)}
  var due = 0'i64
  var extensions = 0
  var needed = minReviewers
  var contested = false
  var seats, wanted = 0
  for reg in l.pending:
    if reg.paper.id == pid:
      due = reg.reviewDue(l)
      extensions = reg.extensions
      needed = l.acceptancesNeeded(reg)
      contested = reg.contested
      seats = reg.candidates.len
      wanted = l.seats(reg)
  # declined (or withdrawn after reviews), and when it may come back
  var closed = newJNull()
  if l.closed.hasKey(pid):
    let c = l.closed[pid]
    closed = %*{"declined": c.declined, "why": c.why, "at": c.at, "final": c.final,
                "resubmitted": c.resubmitted,
                "comesBackAt": (if c.declined and not c.final and not c.resubmitted:
                                  c.at + resubmitWaitDays * daySeconds else: 0'i64)}
  var unclaimed = 0
  for slot in l.heldReviews.keys:
    if slot.startsWith(pid & "|"): inc unclaimed
  %*{"paper": pid, "committed": l.isCommitted(pid), "unclaimed": unclaimed,
     "due": due, "extensions": extensions, "reviews": reviews,
     "needed": needed, "contested": contested, "seats": seats, "wanted": wanted,
     "closed": closed,
     "history": l.histories.getOrDefault(pid),
     "publication": l.publications.getOrDefault(pid), "revealed": revealed}

proc isReviewOf*(record: JsonNode; pid: string): bool =
  record{"t"}.getStr == rkReview and record{"paperId"}.getStr == pid

proc lookupJson*(l: Ledger; doi, dagid: string): JsonNode =
  ## The committed paper a citation names, or nil if it is not on the DAG.
  let doi = doi.toLowerAscii
  var pid = ""
  if doi.len > 0 and l.genesisDoi.hasKey(doi): pid = l.genesisDoi[doi]
  elif dagid.len > 0 and l.isCommitted(dagid): pid = dagid
  elif doi.len > 0:
    for id, p in l.papers:                   # a committed paper cited by DOI
      for c in p.citations:
        if c.doi == doi and l.isCommitted(c.paperId): pid = c.paperId
  if pid.len == 0: return nil
  let c = l.concernOf(pid)
  %*{"paperId": pid, "doi": doi, "reviewed": not l.papers[pid].imported,
     "status": $l.status(pid), "title": l.papers[pid].title,
     "concernUntil": c.until, "reasons": c.reasons,
     "answers": c.answers.mapIt(%*{"document": it.address, "signer": it.signer, "at": it.at})}

proc claimableJson*(l: Ledger; tag: string): JsonNode =
  ## Published papers holding pay for a reviewer pseudonym.
  var items = newJArray()
  for slot, amount in l.heldReviews:
    let bar = slot.find('|')
    if bar > 0 and slot[bar + 1 .. ^1] == tag:
      let pid = slot[0 ..< bar]
      items.add %*{"paperId": pid, "seed": l.seeds.getOrDefault(pid), "amount": amount}
  %*{"tag": tag, "papers": items}

proc trustJson*(l: Ledger; key: string): JsonNode =
  let score = l.trustScores().getOrDefault(key)
  %*{"key": key, "trust": score, "unit": trustUnit, "floor": l.trustFloor,
     "eligible": l.trustFloor == 0 or score >= l.trustFloor}

proc keysJson*(l: Ledger; orcid: string): JsonNode =
  ## The keys declared for an ORCID iD, not revoked.
  var keys: seq[string]
  for k in l.keysOf(orcid):
    if not l.isRevoked(k): keys.add k
  %*{"orcid": orcid, "keys": keys}
