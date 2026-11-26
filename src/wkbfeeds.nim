## wkbfeeds.nim -- per-key feeds, fork proofs, witness checkpoints, finality.
##
## The ledger without a server (wkb-dag-tox/docs/design.org). Every key
## writes its own feed: a chain of signed entries, each with its sequence
## number, the hash of the previous entry, its author's clock and the
## hashes of the entries it depends on (`cites`), around a record as the
## ledger knows it (a sign-off, a preprint, ...). Peers copy feeds from
## anyone, since every entry is signed and chained.
##
## Two entries with the same sequence number in one feed are a fork: the
## pair is a proof anyone can check, and the key is frozen from the forked
## entry on. Anonymous records (ring-signed reviews) belong to no feed: they
## are loose, known by their hash.
##
## A few witnesses write checkpoints in their own feeds: the latest entry
## they hold from every feed, and the loose records they hold. An entry or
## loose record is final once `quorum` witnesses have covered it. Final
## entries are put in one order every peer computes alike from the same set
## (`finalOrder`): dependencies first, then by clock and hash.
##
## This module knows nothing of Tox; peers here are values in memory, and
## `syncPair` stands in for what the Tox peer will send.

import std/[algorithm, json, sequtils, sets, tables]
import wkbidentity, wkbrecords

const
  rkCheckpoint* = "dag-checkpoint"
  maxAhead* = 3600'i64        ## an entry's clock may run this far ahead of ours

type
  Entry* = object
    author*: string           ## key id of the feed
    seq*: int                 ## 1, 2, ...
    prev*: string             ## hash of entry `seq - 1` ("" for the first)
    at*: int64                ## the author's clock (Unix seconds)
    cites*: seq[string]       ## hashes of entries and loose records it depends on
    body*: JsonNode           ## the record
    sig*: string              ## by `author` over `entryText`

  ForkProof* = object
    ## Two signed entries of one feed with the same sequence number.
    a*, b*: Entry

  AddResult* = enum
    arAdded                   ## appended (and any waiting entries after it)
    arDuplicate               ## already held
    arWaiting                 ## ahead of a gap: kept until the gap is filled
    arFork                    ## conflicts with a held entry: the key is frozen
    arFrozen                  ## the key is frozen: entries from the fork on are ignored
    arRefused                 ## bad signature, broken chain, clock, ...

  Peer* = object
    ## What one Cartouche holds.
    feeds*: Table[string, seq[Entry]]    ## author -> entries 1 .. n, contiguous
    waiting*: Table[string, seq[Entry]]  ## author -> entries past a gap
    loose*: Table[string, JsonNode]      ## hash -> anonymous record
    forks*: Table[string, ForkProof]     ## frozen authors, with the proof
    index*: Table[string, (string, int)] ## entry hash -> (author, seq)

# -- entries ------------------------------------------------------------------------

proc entryText*(e: Entry): string =
  ## The exact bytes an entry signs.
  result = "wkb-feed\nauthor " & e.author & "\nseq " & $e.seq & "\nprev " & e.prev &
           "\nat " & $e.at & "\ncites"
  for c in e.cites: result.add " " & c
  result.add "\nbody " & $e.body

proc hashOf*(e: Entry): string =
  ## An entry's address: the hash of what it signs and its signature.
  blake2b256(e.entryText & "\nsig " & e.sig)

proc looseHash*(record: JsonNode): string =
  ## A loose record's address.
  blake2b256("wkb-loose\n" & $record)

proc head*(p: Peer; author: string): int =
  ## How many entries of `author`'s feed this peer holds.
  p.feeds.getOrDefault(author).len

proc lastHash(p: Peer; author: string): string =
  let f = p.feeds.getOrDefault(author)
  if f.len > 0: f[^1].hashOf else: ""

proc write*(p: var Peer; id: Identity; body: JsonNode; at: int64;
            cites: seq[string] = @[]): Entry =
  ## Append a new entry to `id`'s own feed (held by `p`) and return it.
  let author = id.keyId
  result = Entry(author: author, seq: p.head(author) + 1, prev: p.lastHash(author),
                 at: at, cites: cites, body: body)
  result.sig = id.sign(result.entryText)
  p.feeds.mgetOrPut(author, @[]).add result
  p.index[result.hashOf] = (author, result.seq)

# -- receiving -----------------------------------------------------------------------

proc verifyFork*(f: ForkProof): bool =
  ## Both entries signed by the same key, same position, different content.
  f.a.author == f.b.author and f.a.seq == f.b.seq and f.a.hashOf != f.b.hashOf and
    verify(f.a.author, f.a.entryText, f.a.sig) and verify(f.b.author, f.b.entryText, f.b.sig)

proc freeze(p: var Peer; f: ForkProof) =
  ## Keep the feed up to the entry before the fork; drop the rest.
  let author = f.a.author
  p.forks[author] = f
  var feed = p.feeds.getOrDefault(author)
  if feed.len >= f.a.seq:
    for e in feed[f.a.seq - 1 .. ^1]: p.index.del e.hashOf
    feed.setLen f.a.seq - 1
    p.feeds[author] = feed
  p.waiting.del author

proc addFork*(p: var Peer; f: ForkProof): bool =
  ## Take a fork proof from a peer; false if it does not verify.
  if not f.verifyFork: return false
  if p.forks.hasKey(f.a.author) and p.forks[f.a.author].a.seq <= f.a.seq: return true
  p.freeze(f)
  true

proc drain(p: var Peer; author: string)

proc add*(p: var Peer; e: Entry; now = 0'i64): AddResult =
  ## Take an entry from any peer. `now` (if given) bounds the author's clock.
  if e.author.len == 0 or e.seq < 1 or e.body.isNil: return arRefused
  if not verify(e.author, e.entryText, e.sig): return arRefused
  if p.forks.hasKey(e.author) and e.seq >= p.forks[e.author].a.seq: return arFrozen
  if now > 0 and e.at > now + maxAhead: return arRefused
  let have = p.head(e.author)
  if e.seq <= have:
    let held = p.feeds[e.author][e.seq - 1]
    if held.hashOf == e.hashOf: return arDuplicate
    p.freeze(ForkProof(a: held, b: e))
    return arFork
  if e.seq > have + 1:
    var w = p.waiting.getOrDefault(e.author)
    for x in w:
      if x.seq == e.seq:
        if x.hashOf == e.hashOf: return arDuplicate
        p.freeze(ForkProof(a: x, b: e))
        return arFork
    w.add e
    p.waiting[e.author] = w
    return arWaiting
  if e.prev != p.lastHash(e.author): return arRefused   # descends from an entry we lack
  if have > 0 and e.at < p.feeds[e.author][^1].at: return arRefused
  p.feeds.mgetOrPut(e.author, @[]).add e
  p.index[e.hashOf] = (e.author, e.seq)
  p.drain(e.author)
  arAdded

proc drain(p: var Peer; author: string) =
  ## Entries that were waiting for a gap that is now filled.
  var w = p.waiting.getOrDefault(author)
  if w.len == 0: return
  p.waiting.del author
  w.sort(proc(a, b: Entry): int = cmp(a.seq, b.seq))
  for e in w: discard p.add(e)

proc addLoose*(p: var Peer; record: JsonNode): string =
  ## Hold an anonymous record; returns its hash. (Its own signature, a ring
  ## signature, is checked by the ledger, which knows the ring.)
  result = record.looseHash
  p.loose[result] = record

# -- sync -----------------------------------------------------------------------------

proc heads*(p: Peer): Table[string, int] =
  for author, f in p.feeds: result[author] = f.len

proc entriesAfter*(p: Peer; theirs: Table[string, int]): seq[Entry] =
  ## What a peer with these heads lacks, feed by feed, in order.
  for author, f in p.feeds:
    for e in f[min(theirs.getOrDefault(author), f.len) .. ^1]: result.add e

proc syncPair*(a, b: var Peer) =
  ## One exchange between two peers: fork proofs, feeds, loose records.
  for _, f in a.forks: discard b.addFork(f)
  for _, f in b.forks: discard a.addFork(f)
  for e in a.entriesAfter(b.heads): discard b.add(e)
  for e in b.entriesAfter(a.heads): discard a.add(e)
  for h, r in a.loose:
    if not b.loose.hasKey(h): b.loose[h] = r
  for h, r in b.loose:
    if not a.loose.hasKey(h): a.loose[h] = r

# -- checkpoints and finality ------------------------------------------------------------

proc checkpointBody*(p: Peer): JsonNode =
  ## What a witness holds now: every feed's head and every loose record.
  var hs = newJObject()
  var authors: seq[string]
  for author, _ in p.feeds: authors.add author
  authors.sort
  for a in authors: hs[a] = %p.head(a)
  var ls: seq[string]
  for h, _ in p.loose: ls.add h
  ls.sort
  %*{"t": rkCheckpoint, "heads": hs, "loose": ls}

proc writeCheckpoint*(p: var Peer; witness: Identity; at: int64): Entry =
  ## A witness records what it holds, in its own feed.
  p.write(witness, p.checkpointBody, at)

proc covers(cp: JsonNode; author: string; seq: int): bool =
  cp{"heads"}{author}.getInt(0) >= seq

proc coveredBy*(p: Peer; author: string; seq: int; witnesses: seq[string]): seq[string] =
  ## The witnesses whose checkpoints (as held here) include entry `seq` of `author`.
  for w in witnesses:
    for e in p.feeds.getOrDefault(w):
      if e.body{"t"}.getStr == rkCheckpoint and e.body.covers(author, seq):
        result.add w
        break

proc isFinal*(p: Peer; author: string; seq: int; witnesses: seq[string]; quorum: int): bool =
  p.coveredBy(author, seq, witnesses).len >= quorum

proc isFinalLoose*(p: Peer; hash: string; witnesses: seq[string]; quorum: int): bool =
  var n = 0
  for w in witnesses:
    for e in p.feeds.getOrDefault(w):
      if e.body{"t"}.getStr == rkCheckpoint and hash in e.body{"loose"}.getElems.mapIt(it.getStr):
        inc n
        break
  n >= quorum

proc finalOrder*(p: Peer; witnesses: seq[string]; quorum: int): seq[Entry] =
  ## Every final entry, in an order any peer holding the same entries
  ## computes alike: an entry comes after the previous entry of its feed and
  ## after every entry it cites; among the entries ready at each step, the
  ## earliest clock goes first, then the lowest hash. (Checkpoints themselves
  ## are not records of the ledger and are left out.)
  var final: Table[string, Entry]
  for author, f in p.feeds:
    for e in f:
      if e.body{"t"}.getStr != rkCheckpoint and p.isFinal(author, e.seq, witnesses, quorum):
        final[e.hashOf] = e
  var deps: Table[string, seq[string]]
  for h, e in final:
    var d: seq[string]
    if e.prev.len > 0 and final.hasKey(e.prev): d.add e.prev
    for c in e.cites:
      if final.hasKey(c): d.add c
    deps[h] = d
  var done: HashSet[string]
  while done.len < final.len:
    var ready: seq[Entry]
    for h, e in final:
      if h notin done and deps[h].allIt(it in done): ready.add e
    if ready.len == 0: break                    # a cycle cannot be signed; never happens
    ready.sort(proc(a, b: Entry): int =
      result = cmp(a.at, b.at)
      if result == 0: result = cmp(a.hashOf, b.hashOf))
    let first = ready[0]
    result.add first
    done.incl first.hashOf
