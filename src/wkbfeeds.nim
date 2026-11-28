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

import std/[algorithm, json, sets, strutils, tables]
import wkbdag, wkbidentity, wkbrecords, wkbstate

const
  rkCheckpoint* = "dag-checkpoint"
  rkAttest* = "dag-attest"   ## a witness's result of checking a record against ORCID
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
    hash*: string             ## its address, kept once computed (not sent: see `toJson`)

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

proc computeHash(e: Entry): string = blake2b256(e.entryText & "\nsig " & e.sig)

proc hashOf*(e: Entry): string =
  ## An entry's address: the hash of what it signs and its signature.
  if e.hash.len > 0: e.hash else: e.computeHash

proc looseHash*(record: JsonNode): string =
  ## A loose record's address.
  blake2b256("wkb-loose\n" & $record)

proc head*(p: Peer; author: string): int =
  ## How many entries of `author`'s feed this peer holds.
  if p.feeds.hasKey(author): p.feeds[author].len else: 0

proc lastHash(p: Peer; author: string): string =
  if p.head(author) > 0: p.feeds[author][^1].hashOf else: ""

proc write*(p: var Peer; id: Identity; body: JsonNode; at: int64;
            cites: seq[string] = @[]): Entry =
  ## Append a new entry to `id`'s own feed (held by `p`) and return it.
  let author = id.keyId
  result = Entry(author: author, seq: p.head(author) + 1, prev: p.lastHash(author),
                 at: at, cites: cites, body: body)
  result.sig = id.sign(result.entryText)
  result.hash = result.computeHash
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

proc add*(p: var Peer; e0: Entry; now = 0'i64): AddResult =
  ## Take an entry from any peer. `now` (if given) bounds the author's clock.
  if e0.author.len == 0 or e0.seq < 1 or e0.body.isNil: return arRefused
  if not verify(e0.author, e0.entryText, e0.sig): return arRefused
  var e = e0
  e.hash = e0.computeHash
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
  for author in p.feeds.keys: result[author] = p.feeds[author].len

proc entriesAfter*(p: Peer; theirs: Table[string, int]): seq[Entry] =
  ## What a peer with these heads lacks, feed by feed, in order.
  for author in p.feeds.keys:
    let n = p.feeds[author].len
    for i in min(theirs.getOrDefault(author), n) ..< n: result.add p.feeds[author][i]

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
# A witness's checkpoint cites the latest checkpoints of the other witnesses
# it holds, so the witnesses' checkpoints form a small DAG of their own. They
# are put in one order (dependencies first, ties by hash). A checkpoint is
# stable once a quorum of witnesses have it in their history; only stable
# checkpoints count, taken in order and stopping at the first unstable one.
# A record takes its place at the first counted checkpoint in whose history a
# quorum of witnesses cover it, so a record that arrives late lands after
# everything already final, and nothing already final moves.

type
  FinalItem* = object
    ## A final record, in the ledger's order.
    record*: JsonNode         ## the record as the ledger applies it
    author*: string           ## its feed's key ("" for a loose record)
    hash*: string             ## entry or loose hash
    at*: int64                ## when it became final: the checkpoint's clock
    checkpoint*: string       ## hash of the checkpoint that made it final

proc isCheckpoint(e: Entry): bool = e.body{"t"}.getStr == rkCheckpoint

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

proc latestCheckpoint(p: Peer; witness: string): string =
  for i in countdown(p.head(witness) - 1, 0):
    if p.feeds[witness][i].isCheckpoint: return p.feeds[witness][i].hashOf

proc writeCheckpoint*(p: var Peer; witness: Identity; witnesses: seq[string];
                      at: int64): Entry =
  ## A witness records what it holds, in its own feed, citing the other
  ## witnesses' latest checkpoints.
  var cites: seq[string]
  for w in witnesses:
    if w != witness.keyId:
      let h = p.latestCheckpoint(w)
      if h.len > 0: cites.add h
  p.write(witness, p.checkpointBody, at, cites)

proc topo(items: Table[string, Entry]; tie: proc(a, b: Entry): int {.nimcall, gcsafe.};
          after: Table[string, seq[string]] = initTable[string, seq[string]]()): seq[Entry] =
  ## Dependencies first (previous entry of the feed, cited entries), ties by
  ## `tie`. `after` adds wishes: an entry goes after those too, unless that
  ## would leave nothing to place (they cite it), when the wish gives way.
  var done: HashSet[string]
  while done.len < items.len:
    var ready, wished: seq[Entry]
    for h, e in items:
      if h in done: continue
      var ok = e.prev.len == 0 or not items.hasKey(e.prev) or e.prev in done
      for c in e.cites:
        if items.hasKey(c) and c notin done: ok = false
      if not ok: continue
      ready.add e
      var waits = false
      for c in after.getOrDefault(h):
        if items.hasKey(c) and c notin done: waits = true
      if not waits: wished.add e
    if ready.len == 0: break
    let pick = if wished.len > 0: wished else: ready
    var best = pick[0]
    for e in pick:
      if tie(e, best) < 0: best = e
    result.add best
    done.incl best.hashOf

proc byHash(a, b: Entry): int = cmp(a.hashOf, b.hashOf)
proc byClock(a, b: Entry): int =
  result = cmp(a.at, b.at)
  if result == 0: result = cmp(a.hashOf, b.hashOf)

proc checkpoints*(p: Peer; witnesses: seq[string]): seq[Entry] =
  ## Every witness checkpoint held, in the order every peer computes alike.
  var cps: Table[string, Entry]
  for w in witnesses:
    if not p.feeds.hasKey(w): continue
    for e in p.feeds[w]:
      if e.isCheckpoint: cps[e.hashOf] = e
  topo(cps, byHash)

proc history(p: Peer; cps: Table[string, Entry]; c: string): HashSet[string] =
  ## `c` and every checkpoint before it: its feed's earlier checkpoints and
  ## those it cites, transitively.
  var todo = @[c]
  while todo.len > 0:
    let h = todo.pop
    if h in result or not cps.hasKey(h): continue
    result.incl h
    let e = cps[h]
    for c2 in e.cites: todo.add c2
    let (author, seq) = (e.author, e.seq)
    for i in countdown(min(seq, p.head(author)) - 2, 0):
      if p.feeds[author][i].isCheckpoint:
        todo.add p.feeds[author][i].hashOf
        break

proc referenceDois*(record: JsonNode): seq[string] =
  ## The DOIs a paper record (or a revision's paper) cites: witnesses import
  ## those not on the ledger yet from Crossref, writing the imports in their
  ## own feeds.
  let paper = if record{"t"}.getStr in [rkRevision, rkResubmission]: record{"paper"} else: record
  for r in paper{"references"}.getElems:
    let doi = r{"doi"}.getStr.toLowerAscii
    if doi.len > 0 and doi notin result: result.add doi

proc finalItems*(p: Peer; witnesses: seq[string]; quorum: int): seq[FinalItem] =
  ## Every final record (feed entries and loose records, checkpoints left
  ## out), in the ledger's order.
  let order = p.checkpoints(witnesses)
  var cps: Table[string, Entry]
  for e in order: cps[e.hashOf] = e
  var hist: Table[string, HashSet[string]]
  for e in order: hist[e.hashOf] = p.history(cps, e.hashOf)
  # stable: a quorum of witnesses have it in some checkpoint's history
  proc stable(h: string): bool =
    var ws: HashSet[string]
    for e in order:
      if h in hist[e.hashOf]: ws.incl e.author
    ws.len >= quorum
  var placed: HashSet[string]
  var clock = 0'i64
  for c in order:
    if not stable(c.hashOf): break
    # per witness, the highest head and the loose records within c's history
    var tops: Table[string, Table[string, int]]
    var looseBy: Table[string, HashSet[string]]
    for h in hist[c.hashOf]:
      let cp = cps[h]
      var t = tops.getOrDefault(cp.author)
      for author, n in cp.body{"heads"}.getFields:
        t[author] = max(t.getOrDefault(author), n.getInt)
      tops[cp.author] = t
      var l = looseBy.getOrDefault(cp.author)
      for x in cp.body{"loose"}.getElems: l.incl x.getStr
      looseBy[cp.author] = l
    clock = max(clock, c.at)
    # feed entries a quorum covers here, not placed before
    var batch: Table[string, Entry]
    for author in p.feeds.keys:
      var heights: seq[int]
      for _, t in tops: heights.add t.getOrDefault(author)
      heights.sort(Descending)
      let upto = if heights.len >= quorum: min(heights[quorum - 1], p.feeds[author].len) else: 0
      for i in 0 ..< upto:
        let h = p.feeds[author][i].hashOf
        if not p.feeds[author][i].isCheckpoint and h notin placed: batch[h] = p.feeds[author][i]
    # an entry waits while anything it cites, or the entry before it in its
    # feed, is not placed yet (it may be covered only at a later checkpoint)
    proc ready(h: string): bool =
      ## placed already, in this batch, or a checkpoint (never placed: not a record)
      if h in placed or batch.hasKey(h): return true
      if p.index.hasKey(h):
        let (author, seq) = p.index[h]
        return p.feeds[author][seq - 1].isCheckpoint
      false
    var changed = true
    while changed:
      changed = false
      for h, e in batch:
        var ok = e.seq == 1 or ready(p.feeds[e.author][e.seq - 2].hashOf)
        for cited in e.cites:
          if not ready(cited): ok = false
        if not ok:
          batch.del h
          changed = true
          break
    # a paper comes after the witnesses' imports of the works it references
    # that became final with it (so its citations of them count)
    var imports: Table[string, seq[string]]
    for h, e in batch:
      if e.body{"t"}.getStr == rkImport and e.author in witnesses:
        imports.mgetOrPut(e.body{"doi"}.getStr.toLowerAscii, @[]).add h
    var after: Table[string, seq[string]]
    if imports.len > 0:
      for h, e in batch:
        for doi in e.body.referenceDois:
          for i in imports.getOrDefault(doi): after.mgetOrPut(h, @[]).add i
    for e in topo(batch, byClock, after):
      result.add FinalItem(record: e.body, author: e.author, hash: e.hashOf,
                           at: clock, checkpoint: c.hashOf)
      placed.incl e.hashOf
    # loose records a quorum holds here
    var loose: seq[string]
    for h, _ in p.loose:
      if h in placed: continue
      var n = 0
      for _, l in looseBy:
        if h in l: inc n
      if n >= quorum: loose.add h
    loose.sort
    for h in loose:
      result.add FinalItem(record: p.loose[h], hash: h, at: clock, checkpoint: c.hashOf)
      placed.incl h

proc isFinal*(p: Peer; author: string; seq: int; witnesses: seq[string]; quorum: int): bool =
  if seq < 1 or seq > p.head(author): return false
  let h = p.feeds[author][seq - 1].hashOf
  for it in p.finalItems(witnesses, quorum):
    if it.hash == h: return true

proc isFinalLoose*(p: Peer; hash: string; witnesses: seq[string]; quorum: int): bool =
  for it in p.finalItems(witnesses, quorum):
    if it.hash == hash: return true

# -- attestations: checks against ORCID ------------------------------------------------------
# A faucet claim and a preprint depend on ORCID records, which change over
# time, so peers checking them at different moments could disagree. The
# witnesses check them when they first meet them and write the result in
# their own feed; the ledger decides from those attestations, which do not
# change. A record that needs them takes effect where a quorum of witnesses
# have attested it (in the final order), or is refused if a quorum say no.

proc needsAttestation*(record: JsonNode; requireSignatures: bool): bool =
  ## Faucet claims (the key on its ORCID record, a published work there) and
  ## preprints (each author's key on their ORCID record), on signed ledgers.
  requireSignatures and record{"t"}.getStr in [rkFaucet, rkPreprint]

proc attestBody*(entry: string; ok: bool; note = ""): JsonNode =
  %*{"t": rkAttest, "entry": entry, "ok": ok, "note": note}

proc attest*(p: var Peer; witness: Identity; entry: string; ok: bool; at: int64;
             note = ""): Entry =
  ## A witness records the result of its ORCID checks on entry `entry`.
  p.write(witness, attestBody(entry, ok, note), at, @[entry])

# -- the ledger from final records ----------------------------------------------------------

proc payerOf(record: JsonNode): string =
  ## Whose coins a record spends, if any: such a record must come from that
  ## key's own feed, so spending twice is a fork of that feed.
  case record{"t"}.getStr
  of rkPaper, rkPreprint:
    let authors = record{"authors"}.getElems
    if authors.len > 0: authors[0].getStr else: ""
  of rkTransfer: record{"from"}.getStr
  of rkFaucet: record{"to"}.getStr
  else: ""

proc replayFinalLog*(genesis: JsonNode; items: seq[FinalItem]; witnesses: seq[string];
                     quorum: int): tuple[ledger: Ledger; refused: seq[(FinalItem, string)];
                                         applied: seq[JsonNode]] =
  ## `replayFinal`, and the records as the ledger applied them (genesis first,
  ## each stamped): replaying those in order with `applyRecord` gives the
  ## same ledger, as an archive's log does.
  discard result.ledger.applyRecord(genesis, first = true)
  result.applied.add genesis
  var yes, no: Table[string, seq[string]]       # entry -> witnesses that said so
  var held: Table[string, FinalItem]            # waiting for attestations
  var queue: seq[FinalItem]
  for it0 in items:
    queue.setLen 0
    if it0.record{"t"}.getStr == rkAttest:
      if it0.author in witnesses:
        let target = it0.record{"entry"}.getStr
        var t = if it0.record{"ok"}.getBool: yes.getOrDefault(target) else: no.getOrDefault(target)
        if it0.author notin t: t.add it0.author
        if it0.record{"ok"}.getBool: yes[target] = t else: no[target] = t
        if held.hasKey(target):
          var waiting = held[target]
          if t.len >= quorum:
            held.del target
            if it0.record{"ok"}.getBool:
              waiting.at = it0.at
              queue.add waiting
            else:
              result.refused.add (waiting, "a majority of witnesses found it fails the ORCID checks")
      if queue.len == 0: continue
    elif it0.record.needsAttestation(result.ledger.requireSignatures) and
         yes.getOrDefault(it0.hash).len < quorum:
      if no.getOrDefault(it0.hash).len >= quorum:
        result.refused.add (it0, "a majority of witnesses found it fails the ORCID checks")
      else:
        held[it0.hash] = it0
      continue
    else:
      queue.add it0
    for it in queue:
      let payer = it.record.payerOf
      let why =
        if it.author.len == 0 and it.record{"t"}.getStr != rkReview:
          "only an anonymous review travels outside a feed"
        elif it.record{"t"}.getStr == rkImport and it.author notin witnesses:
          "works are imported by the witnesses (an import names who is paid for citations)"
        elif payer.len > 0 and payer != treasuryId and payer != it.author:
          "spends coins of " & payer & " from another key's feed"
        elif payer == treasuryId and it.author notin result.ledger.funders:
          "spends the treasury from a feed that is not a funder's"
        else: ""
      if why.len > 0:
        result.refused.add (it, why)
        continue
      var r = it.record.copy
      r["at"] = %max(it.at, result.ledger.now)
      try:
        discard result.ledger.applyRecord(r, first = false)
        result.applied.add r
      except LedgerError, KeyError, ValueError:
        result.refused.add (it, getCurrentExceptionMsg())

proc replayFinal*(genesis: JsonNode; items: seq[FinalItem]; witnesses: seq[string];
                  quorum: int): tuple[ledger: Ledger; refused: seq[(FinalItem, string)]] =
  ## The ledger the final records describe: genesis (fixed for the network),
  ## then every final record in order, each stamped with the time it became
  ## final. A record the ledger refuses stays where it is and changes nothing.
  ## A record that needs attestations waits for a quorum of them.
  let (l, refused, _) = replayFinalLog(genesis, items, witnesses, quorum)
  (l, refused)

# -- state roots, trimming, and answers with proofs ---------------------------------------------
# A Cartouche that keeps only part of the ledger checks what it asks against
# a state root the witnesses agree on. Each witness puts in its checkpoint the
# number of final records it has applied and the root of the state they give;
# a root counts once a quorum of witnesses report the same one for the same
# number. A full peer answers a question with a Merkle proof against that
# state.

proc stateAt*(genesis: JsonNode; items: seq[FinalItem]; n: int; witnesses: seq[string];
              quorum: int): Ledger =
  ## The ledger after the first `n` final records.
  replayFinal(genesis, items[0 ..< min(n, items.len)], witnesses, quorum).ledger

proc writeCheckpoint*(p: var Peer; witness: Identity; witnesses: seq[string]; at: int64;
                      genesis: JsonNode; quorum: int): Entry =
  ## A checkpoint that also carries the state root after every final record
  ## this witness holds (it can rebuild the ledger: it keeps everything).
  ## It also confirms the roots in the other witnesses' latest checkpoints
  ## that it computes alike, so roots taken at different moments still
  ## reach a quorum.
  let items = p.finalItems(witnesses, quorum)
  var body = p.checkpointBody
  body["final"] = %items.len
  body["root"] = %stateAt(genesis, items, items.len, witnesses, quorum).stateRoot
  var cites: seq[string]
  var confirms = newJArray()
  for w in witnesses:
    if w == witness.keyId: continue
    let h = p.latestCheckpoint(w)
    if h.len == 0: continue
    cites.add h
    let (author, seq) = p.index[h]
    let other = p.feeds[author][seq - 1].body
    if other.hasKey("root") and other{"final"}.getInt <= items.len:
      let n = other{"final"}.getInt
      if stateAt(genesis, items, n, witnesses, quorum).stateRoot == other{"root"}.getStr:
        confirms.add %*{"final": n, "root": other{"root"}.getStr}
  body["confirms"] = confirms
  p.write(witness, body, at, cites)

proc agreedRoot*(p: Peer; witnesses: seq[string]; quorum: int):
    tuple[final: int; root: string] =
  ## The latest state root a quorum of witnesses report alike, with the
  ## number of final records it covers; (0, "") when there is none yet.
  var seen: Table[(int, string), seq[string]]
  for w in witnesses:
    if not p.feeds.hasKey(w): continue
    for e in p.feeds[w]:
      if not e.isCheckpoint or not e.body.hasKey("root"): continue
      var claims = @[(e.body{"final"}.getInt, e.body{"root"}.getStr)]
      for c in e.body{"confirms"}.getElems:
        claims.add (c{"final"}.getInt, c{"root"}.getStr)
      for k in claims:
        var ws = seen.getOrDefault(k)
        if w notin ws: ws.add w
        seen[k] = ws
  for k, ws in seen:
    if ws.len >= quorum and k[0] > result.final: result = (k[0], k[1])

proc answer*(genesis: JsonNode; p: Peer; n: int; key: string; witnesses: seq[string];
             quorum: int): tuple[found: bool; proof: Proof] =
  ## A full peer's answer about leaf `key` in the state after `n` final
  ## records (the agreed root's), with its proof.
  stateAt(genesis, p.finalItems(witnesses, quorum), n, witnesses, quorum).stateLeaves.prove(key)

proc checkAnswer*(p: Peer; proof: Proof; witnesses: seq[string]; quorum: int): bool =
  ## A light peer checks an answer against the root its witnesses agree on.
  let (n, root) = p.agreedRoot(witnesses, quorum)
  n > 0 and proof.verify(root)

proc inSlice*(author, me: string; digits: int): bool =
  ## The feeds a peer keeps for everyone: those whose key hash starts like
  ## its own, on `digits` hex digits (16^digits slices).
  digits <= 0 or blake2b256(author)[0 ..< digits] == blake2b256(me)[0 ..< digits]

proc trim*(p: var Peer; me: string; keep: HashSet[string]; witnesses: seq[string];
           digits: int) =
  ## Keep its own feed, the feeds in `keep` (co-authors, papers it signed off,
  ## reviewed or cites), the witnesses' (checkpoints), and its slice; drop
  ## the rest. Loose records stay (reviews of papers it may need).
  var drop: seq[string]
  for author, _ in p.feeds:
    if author != me and author notin keep and author notin witnesses and
       not author.inSlice(me, digits):
      drop.add author
  for author in drop:
    for e in p.feeds[author]: p.index.del e.hashOf
    p.feeds.del author
    p.waiting.del author

# -- on the wire ----------------------------------------------------------------------------------

proc toJson*(e: Entry): JsonNode =
  %*{"author": e.author, "seq": e.seq, "prev": e.prev, "at": e.at,
     "cites": e.cites, "body": e.body, "sig": e.sig}

proc entryOf*(j: JsonNode): Entry =
  ## An entry as sent; its signature is checked by `add`.
  result = Entry(author: j{"author"}.getStr, seq: j{"seq"}.getInt, prev: j{"prev"}.getStr,
                 at: j{"at"}.getBiggestInt.int64, body: j{"body"}, sig: j{"sig"}.getStr)
  for c in j{"cites"}.getElems: result.cites.add c.getStr

proc toJson*(f: ForkProof): JsonNode = %*{"a": f.a.toJson, "b": f.b.toJson}

proc forkOf*(j: JsonNode): ForkProof = ForkProof(a: j{"a"}.entryOf, b: j{"b"}.entryOf)
