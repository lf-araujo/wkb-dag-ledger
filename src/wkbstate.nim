## wkbstate.nim -- the ledger state as Merkle leaves, its root, and proofs.
##
## A Cartouche that keeps only part of the ledger (wkb-dag-tox design, "What
## each Cartouche keeps") cannot rebuild the state itself. It asks a peer
## that can, and checks the answer with a Merkle proof against a state root
## the witnesses agree on. The state is a sorted list of (key, value)
## leaves: one per balance, declared key, paper, acceptance, preprint,
## pending registration, and the sign-offs and consents of each paper. Two
## ledgers with the same state have the same root, wherever they were built.

import std/[algorithm, json, strutils, tables]
import wkbdag, wkbrecords

type
  Leaf* = tuple[key, value: string]

  Step* = object
    ## One level of a proof: the sibling's hash and which side it is on.
    sibling*: string
    left*: bool               ## the sibling is on the left

  Proof* = object
    key*, value*: string
    index*: int
    path*: seq[Step]

proc stateLeaves*(l: Ledger): seq[Leaf] =
  ## Every leaf of the state, sorted by key.
  for id, n in l.balances: result.add ("balance/" & id, $n)
  for key, d in l.declarations:
    result.add ("key/" & key, d.orcid)
    if d.tox.len > 0: result.add ("tox/" & key, d.tox)
  for id, p in l.papers:
    result.add ("paper/" & id, $paperRecord(p))
    if not p.imported: result.add ("committed/" & id, $l.committedAt.getOrDefault(id))
  for doi, id in l.genesisDoi: result.add ("doi/" & doi, id)
  for id, pp in l.preprints:
    result.add ("preprint/" & id, $(%*{"at": pp.at, "publication": pp.publication,
                                        "paper": paperRecord(pp.paper)}))
  for reg in l.pending:
    var reviewers: seq[string]
    for r in reg.reviews: reviewers.add r.reviewerId
    result.add ("pending/" & reg.paper.id, $(%*{
      "paper": paperRecord(reg.paper), "candidates": reg.candidates,
      "extensions": reg.extensions, "drawnAt": reg.drawnAt, "revision": reg.revision,
      "reviewers": reviewers, "due": reg.reviewDue(l), "contested": reg.contested,
      "needed": l.acceptancesNeeded(reg), "resubmits": reg.resubmits}))
  for id, c in l.closed:
    result.add ("closed/" & id, $(%*{"declined": c.declined, "why": c.why, "at": c.at,
      "final": c.final, "resubmitted": c.resubmitted, "seed": c.seed}))
  for id, list in l.signoffs:
    var who: seq[string]
    for s in list:
      who.add(if s.roles.len > 0: s.signer & " " & s.roles.join(",") else: s.signer)
    who.sort
    result.add ("signoffs/" & id, $(%who))
  for id, list in l.consents:
    var who: seq[string]
    for c in list: who.add c.author & "|" & c.attester & "|" & c.basis & "|" & c.due
    who.sort
    result.add ("consents/" & id, $(%who))
  for id, address in l.publications: result.add ("publication/" & id, address)
  for id in l.withdrawn: result.add ("withdrawn/" & id, "1")
  result.sort(proc(a, b: Leaf): int = cmp(a.key, b.key))

proc leafHash(key, value: string): string = blake2b256("wkb-leaf\n" & key & "\n" & value)
proc nodeHash(a, b: string): string = blake2b256("wkb-node\n" & a & b)

proc levels(leaves: seq[Leaf]): seq[seq[string]] =
  ## The tree, bottom up; an odd node at the end of a level goes up unchanged.
  var level: seq[string]
  for (k, v) in leaves: level.add leafHash(k, v)
  if level.len == 0: level.add blake2b256("wkb-empty")
  result.add level
  while level.len > 1:
    var up: seq[string]
    var i = 0
    while i < level.len:
      up.add(if i + 1 < level.len: nodeHash(level[i], level[i + 1]) else: level[i])
      i += 2
    result.add up
    level = up

proc rootOf*(leaves: seq[Leaf]): string = leaves.levels[^1][0]

proc stateRoot*(l: Ledger): string = l.stateLeaves.rootOf

proc prove*(leaves: seq[Leaf]; key: string): tuple[found: bool; proof: Proof] =
  ## The proof of the leaf `key` (leaves sorted by key, as `stateLeaves`).
  var lo = leaves.lowerBound((key, ""), proc(a, b: Leaf): int = cmp(a.key, b.key))
  if lo >= leaves.len or leaves[lo].key != key: return
  let ls = leaves.levels
  var p = Proof(key: key, value: leaves[lo].value, index: lo)
  var i = lo
  for level in ls[0 ..< ^1]:
    let sib = i xor 1
    if sib < level.len: p.path.add Step(sibling: level[sib], left: sib < i)
    i = i div 2
  (true, p)

proc verify*(p: Proof; root: string): bool =
  ## Does this leaf, with this path, give `root`?
  var h = leafHash(p.key, p.value)
  for s in p.path:
    h = if s.left: nodeHash(s.sibling, h) else: nodeHash(h, s.sibling)
  h == root
