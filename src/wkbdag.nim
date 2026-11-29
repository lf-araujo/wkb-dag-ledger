## wkbdag.nim -- a citation-graph DAG ledger for scientific publishing.
##
## The core insight: a citation graph IS a DAG, so the ledger's topology
## mirrors the content's topology. Papers are nodes, citations are edges,
## and the registration fee gives the DAG an economic layer. No editorial
## board, no platform, no server -- just a 3-reviewer threshold.
##
## The DAG ID lives inside the BibTeX entry (a `dagid` field), so the
## citation graph extracts itself from the .bib file. Authors write
## papers in LaTeX as usual; the DAG parses their bibliography and
## builds the edges automatically.
##
## Structure:
##   - Papers are committed in order; citations must point to already-
##     committed papers, so the graph is acyclic by construction.
##   - A paper is committed when >= 3 distinct reviewers accept it.
##     Reviewing needs stake: a founding member, or an author of a
##     committed paper (a coin balance alone is not stake).
##   - The registration fee is distributed to the cited papers' authors
##     and to every reviewer who completed a review, whatever the verdict.
##   - Status (retracted, superseded, corrected, under concern) is a typed
##     edge to the paper, with rules on who may issue it; nothing is
##     mutated or removed.
##   - The genesis registry maps DOIs to DAG IDs for papers imported
##     from the traditional publishing system.
##   - With `byRule`, reviewers are not volunteers: each submission draws
##     a candidate set from the eligible pool, minus conflicts, seeded by
##     the paper hash, and only candidates may review it. A review can be
##     ring-signed over the candidates' ring keys: it proves it came from a
##     candidate, one per candidate, without saying which (`wkbring`).

import std/[tables, strutils, sequtils, algorithm]
import checksums/sha1         # std/sha1 is deprecated (moves out of stdlib)
import wkbbib, wkbidentity, wkbprint
export wkbidentity, wkbprint

const
  minReviewers* = 3            ## the consensus threshold
  coinUnit* = 1_000_000        ## balances, fees and pay are integers in micro-coins:
                               ## exact (every peer computes the same) yet with
                               ## decimals when shown (formatCoins)
  defaultFee* = 10 * coinUnit  ## 10 coins to register a paper
  reviewerShare* = 30          ## % of the fee that goes to reviewers
  faucetAmount* = 5 * coinUnit ## 5 coins given to a new identity (once)
  preprintFee* = 1 * coinUnit  ## posting a preprint: to the treasury
  preprintsPerMonth* = 10      ## preprints a first author may post in 30 days
  monthSeconds* = 2_592_000'i64          ## 30 days
  daySeconds* = 86_400'i64
  defaultReviewDays* = 21                ## the review window: drawn reviewers have
                                         ## this long before the draw may widen
  resubmitWaitDays* = 90                 ## a declined paper may come back once, after this
  samePrint* = 0.9                       ## fingerprint similarity: the same text (unchanged)
  likePrint* = 0.4                       ## ... the same work (a lookalike)
  defaultDrawSize* = 3 * minReviewers  ## K: candidates drawn per paper
  defaultDrawMin* = 2 * minReviewers   ## below this many, the paper waits
  defaultCouncilSeats* = 25
  defaultCouncilQuorum* = 9
  defaultCouncilYears* = 10
  defaultCouncilFrom* = 500              ## reviewed papers: the network is mature
  yearSeconds* = 31_557_600'i64          ## 365.25 days
  defaultFieldMin* = 3 * defaultDrawSize ## FIELD_MIN: a field's own pool, after
                                         ## conflicts, needed to draw from it alone
  trustUnit* = 1_000_000_000_000_000'i64 ## all the trust there is (IDEBT's 1.0)
  retractVoters* = 5                     ## staked non-authors whose votes retract a paper
  concernDays* = 60                      ## ... after it was under concern this long
  authorHitShift* = 1                    ## a misconduct retraction halves its authors'
                                         ## trust (each time, for good) ...
  reviewerHitKeep* = 80                  ## ... and keeps 80% of its accepting reviewers'
  trustSelfShare* = 10                   ## % an expanded path keeps (SELF_SHARE)
  trustMaxDepth* = 10                    ## MAX_DEPTH
  trustMinRatio* = 100_000'i64           ## MIN_RATIO (1e-10 of trustUnit)
  reviewPoolId* = "pool:reviews"       ## where anonymous reviewers' pay goes,
                                       ## until it can be paid unlinkably
  treasuryId* = "treasury"             ## the DAG funder's account: shares nobody
                                       ## can claim go here, and the funder spends
                                       ## it (signed transfers), e.g. selling coins
  commonPoolId* = treasuryId           ## shares nobody can claim (authors of
                                       ## imported works without an ORCID iD)

type
  PaperId* = string            ## SHA-1 hex digest (upgrade target: SHA-256)

  Citation* = object
    paperId*: PaperId         ## the cited paper (must already be committed)
    doi*: string              ## the DOI (for external lookup / genesis)

  Reference* = object
    ## A work cited that is not (yet) a DAG paper: by DOI, or as text when
    ## it has none. Becomes an edge once a paper with that DOI is imported.
    doi*: string
    text*: string

  Artifact* = object
    ## A file the paper's results come from -- data, code, a lockfile --
    ## stored on the archives and cited as "wkb:<address>".
    name*: string
    address*: string            ## BLAKE2b-256 of the file's manifest (wkbfiles)

  Paper* = object
    id*: PaperId              ## hash of title + authors + citations + references
    title*: string
    authors*: seq[string]     ## identities: key ids, or names for unsigned ledgers;
                              ## a co-author without a key: their ORCID iD (covered
                              ## by a `Consent` instead of a sign-off; never first)
    citations*: seq[Citation]
    fee*: int                 ## coins burned to register
    content*: string          ## hash of the manuscript text ("" for imports)
    blob*: string             ## archive address (BLAKE2b-256) of the copy
                              ## reviewers get, a .docx; not part of the id
    references*: seq[Reference]  ## every other work cited (part of the id)
    imported*: bool           ## imported by DOI, not reviewed on the DAG
    authorOrcids*: seq[string]   ## imported: each author's ORCID iD or ""
    artifacts*: seq[Artifact]    ## data/code/lockfiles behind the results (in the id)
    print*: string               ## the text's fingerprint (wkbprint; in the id when
                                 ## present): tells a lookalike of a declined paper

  Preprint* = object
    ## A paper posted without review: a public, timestamped record that this
    ## text existed with these authors (each signed off). It is not on the
    ## DAG: nothing cites it as an edge, it earns nothing, and it can still
    ## be submitted for review (the same paper id, or a later version).
    paper*: Paper
    at*: int64                ## when it was posted (the record's time)
    publication*: string      ## archive address of its page ("" if none)

  Consent* = object
    ## An author's word for a co-author who has not signed off themselves:
    ## "I have their consent to this version" (`basis` "outside": given
    ## outside the DAG, by e-mail, in person, ...) or "they did not reply by
    ## the round's due date, which counts as consent" (`basis` "deadline",
    ## with `due`). It counts only from an author of the paper who has
    ## signed off on it themselves.
    paperId*: PaperId
    author*: string           ## the co-author it covers: key id or ORCID iD
    attester*: string         ## key id of the author who gives it
    basis*: string            ## "outside" | "deadline"
    due*: string              ## basis "deadline": the round's due date (ISO)
    signature*: string        ## hex, by attester over `consentText`

  SignOff* = object
    ## A co-author's consent: "I am an author of this paper, as it stands".
    ## The paper id covers title, authors, citations and content hash, so
    ## a sign-off is void once any of them changes.
    paperId*: PaperId
    signer*: string           ## key id of the co-author
    signature*: string        ## hex, by signer over `signoffText`
    roles*: seq[string]       ## their part, CRediT roles as "role:degree"
                              ## ("formal-analysis:lead"); signed with the rest

  ReviewVerdict* = enum rvAccept, rvReject, rvSendBack, rvAbstain

  Review* = object
    paperId*: PaperId
    reviewerId*: string       ## reviewer's identity (a key id once signed)
    verdict*: ReviewVerdict
    comment*: string
    signature*: string        ## hex, by reviewerId over `reviewText`; for a
                              ## ring review, the encoded ring signature
    reproduced*: string       ## "yes" / "no": the reviewer re-ran the analysis and
                              ## got / did not get the reported results; "" not tried
    ringSize*: int            ## 0: identified review; n: ring-signed over the
                              ## first n candidates (reviewerId = its link tag)
    commentsRef*: string      ## the reviewed document (author metadata
                              ## stripped), an encrypted file on the archives
    commentsKeys*: seq[string] ## its file key sealed to each author, in the
                              ## paper's author order (hex; "" for an author
                              ## without a key)

  Registration* = object
    paper*: Paper
    reviews*: seq[Review]
    seed*: PaperId              ## what seeds the draw: the paper id (a
                                ## revision will keep its original's seed)
    height*: int                ## ledger height (`order.len`) the draw used
    extensions*: int            ## extension draws so far
    drawnAt*: int64             ## when the current review window opened (the
                                ## draw, its latest extension, or the latest
                                ## revision); 0 while waiting for a pool
    candidates*: seq[string]    ## the drawn candidate set; empty = waiting
    byField*: bool              ## drawn from the paper's field, not everyone
    trustAt*: int               ## endorsements on the ledger when drawn (the
                                ## trust floor is evaluated with those only)
    revision*: int              ## 0 as submitted, then 1, 2, ... per revision
    previous*: seq[Review]      ## reviews of the earlier versions, in order
    responses*: seq[string]     ## per revision: the authors' response letter
                                ## (archive address, "" if none)
    history*: seq[PaperId]      ## the earlier versions' ids, oldest first
    contested*: bool            ## a reviewer rejected it: `minReviewers` more seats,
                                ## two more acceptances per standing rejection
    contestRevision*: int       ## the revision it was rejected on (one more allowed)
    extraFee*: int              ## charged on acceptance for the added seats
    resubmits*: PaperId         ## a resubmission: the declined paper it answers
    countFrom*: int             ## `previous` from here count towards rejections
                                ## (a resubmission starts its own count)
    pinned*: bool               ## drawn at `height`/`trustAt` given (a lookalike or
                                ## resubmission keeps its predecessor's reviewers)
    topUps*: seq[tuple[height, trustAt: int]]  ## the draw ran short of seats: later
                                ## pools it took the next reviewers from, in order

  Closed* = object
    ## A paper that left review without acceptance after it had reviews:
    ## declined, or withdrawn by its authors. A lookalike of it (wkbprint)
    ## goes back to its draw; a declined one may come back once, as its
    ## resubmission, `resubmitWaitDays` later.
    paper*: Paper
    seed*: PaperId
    height*, trustAt*: int
    at*: int64                  ## when it closed
    reviews*: seq[Review]       ## every version's reviews, in order
    history*: seq[PaperId]      ## earlier versions
    revision*: int
    declined*: bool             ## declined (else withdrawn)
    why*: string
    final*: bool                ## a resubmission declined: it cannot come back
    resubmitted*: bool          ## it came back once already

  Endorsement* = object
    ## "I vouch for this researcher as a reviewer" (IDEBT's endorsement), or
    ## its withdrawal; signed by the endorser.
    endorser*: string           ## key id
    endorsed*: string           ## key id
    issued*: string             ## ISO date
    withdraw*: bool
    signature*: string
    hit*: int                   ## 0: an endorsement. Else a trust hit the ledger
                                ## itself enters (no endorser) when a paper is
                                ## retracted by others: 1 its author, 2 a reviewer
                                ## who accepted it. In this list so a draw's
                                ## `trustAt` fixes them too.

  Revision* = object
    ## The authors' answer to a send-back: a new version of a pending paper,
    ## with their response to the reviewers, signed by one of its authors.
    old*: PaperId
    paper*: Paper
    response*: string           ## archive address of the response letter
    signer*: string             ## key id of the author who posts it
    signature*: string          ## by signer, over `revisionText`

  StatusKind* = enum
    skRetracts = "retracts"     ## the paper is withdrawn
    skSupersedes = "supersedes" ## a new version replaces it
    skCorrects = "corrects"     ## an erratum; the paper stands
    skConcern = "concern"       ## expression of concern, until resolved
    skResolves = "resolves"     ## lifts the open concerns

  StatusEdge* = object
    kind*: StatusKind
    target*: PaperId            ## the paper the status applies to
    issuers*: seq[string]       ## identities issuing the edge
    reason*: string
    replacement*: PaperId       ## skSupersedes: the new (committed) version

  PaperStatus* = enum
    psCurrent = "current"
    psCorrected = "corrected"
    psSuperseded = "superseded"
    psUnderConcern = "under concern"
    psRetracted = "retracted"

  LedgerError* = object of CatchableError

  ConcernAnswer* = object
    ## An author's answer to a concern about their paper: a document on the
    ## archives (its address), signed. Shown to whoever is about to vote.
    paperId*: PaperId
    address*: string
    signer*: string             ## key id, an author's
    signature*: string
    at*: int64

  StatusVote* = object
    ## One person's signed vote on a committed paper's status: `skConcern`
    ## and `skResolves` by staked non-authors, `skRetracts` by its authors
    ## (all of them retract it) or by staked non-authors (five of them, on a
    ## paper under concern for `concernDays`). The ledger counts the votes.
    kind*: StatusKind
    target*: PaperId
    reason*: string
    voter*: string              ## key id
    signature*: string          ## by voter, over `statusVoteText`
    at*: int64                  ## when recorded (the ledger's time)

  Ledger* = object
    papers*: Table[PaperId, Paper]        ## committed papers (the DAG)
    order*: seq[PaperId]                 ## commitment order (topological)
    balances*: Table[string, int]        ## Tox ID -> coin balance
    pending*: seq[Registration]          ## submitted, awaiting reviews
    supply*: int                         ## total coins minted
    genesisDoi*: Table[string, PaperId]  ## DOI -> DAG ID (imported papers)
    founders*: seq[string]               ## genesis members (reviewing stake)
    edges*: seq[StatusEdge]              ## status edges, in issue order
    declarations*: Table[string, Declaration]  ## key id -> ORCID declaration
    requireSignatures*: bool             ## reviews and sign-offs must be signed
                                         ## by declared keys
    signoffs*: Table[PaperId, seq[SignOff]]  ## co-author consents, by paper
    consents*: Table[PaperId, seq[Consent]]  ## ... given for them by an author
    revocations*: Table[string, Revocation]  ## revoked keys: they sign nothing new
    heldReviews*: Table[string, int]     ## "<paper>|<link tag>" -> an anonymous
                                         ## reviewer's pay, until they claim it
    seeds*: Table[PaperId, PaperId]      ## committed paper -> its draw seed
    revealed*: Table[string, string]     ## "<paper>|<link tag>" -> the reviewer's
                                         ## key, once claimed (after publication)
    publications*: Table[PaperId, string]  ## committed paper -> its published object
                                         ## (archive address: the text with the
                                         ## review history at its end)
    histories*: Table[PaperId, string]   ## committed paper -> its review history
                                         ## (archive address of the document)
    faucetOrcids*: seq[string]           ## ORCID iDs the faucet has paid (once each)
    withdrawn*: seq[PaperId]             ## papers their authors took out of review
    preprints*: Table[PaperId, Preprint] ## posted without review (not the DAG)
    preprintOrder*: seq[PaperId]         ## in the order posted
    feeCredit*: Table[string, int]       ## faucet coins left: pay own fees only,
                                         ## never transferable (no point farming)
    funders*: seq[string]                ## the DAG funder's keys: together control the
                                         ## treasury
    funderQuorum*: int                   ## how many of them must sign a spend
    now*: int64                          ## time of the latest record (seconds; the
                                         ## ordering archive stamps each record)
    genesisAt*: int64                    ## time of the genesis record
    committedAt*: Table[PaperId, int64]  ## when each paper was accepted
    stands*: Table[int, seq[string]]     ## term -> keys willing to serve on the council
    councilSeats*: int                   ## treasury council: seats
    councilQuorum*: int                  ## ... signatures needed for a spend
    councilYears*: int                   ## ... citation window, in years
    councilFrom*: int                    ## ... reviewed papers before it takes over
    transferSeq*: Table[string, int]     ## per account: transfers made (replay guard)
    held*: Table[string, int]            ## coins held for ORCID iDs of imported
                                         ## works' authors, until they declare a key
    byRule*: bool                        ## reviewers drawn by rule, not volunteers
    drawSize*: int                       ## K, candidates per draw
    drawMin*: int                        ## minimum pool after conflicts
    reviewDays*: int                     ## the review window, in days
    fieldMin*: int                       ## FIELD_MIN (0: never route by field)
    endorsements*: seq[Endorsement]      ## in the order recorded
    trustFloor*: int64                   ## least IDEBT trust to be drawn (in
                                         ## trustUnit parts; 0: no floor)
    closed*: Table[PaperId, Closed]      ## declined, or withdrawn after reviews
    statusVotes*: seq[StatusVote]        ## votes for concern, retraction, resolution
    concernSince*: Table[PaperId, int64] ## papers under concern: since when
    answers*: Table[PaperId, seq[ConcernAnswer]]  ## the authors' answers to a concern
    acceptedBy*: Table[PaperId, seq[string]]  ## committed paper -> the reviewers who
                                         ## accepted its final version (key or link tag)

proc formatCoins*(units: int): string =
  ## Micro-coins as coins with decimals, trailing zeros dropped: "10",
  ## "0.75", "-2.5".
  let sign = if units < 0: "-" else: ""
  let a = abs(units)
  result = sign & $(a div coinUnit)
  let frac = a mod coinUnit
  if frac > 0:
    var f = $frac
    while f.len < 6: f = "0" & f
    while f.len > 0 and f[^1] == '0': f.setLen f.len - 1
    result.add "." & f

# -- paper identity (SHA-1; upgrade target: SHA-256) ---------------------------
proc paperHash*(title: string; authors: seq[string];
                citations: seq[Citation]; content = "";
                references: seq[Reference] = @[];
                artifacts: seq[Artifact] = @[]; print = ""): PaperId =
  ## A deterministic, self-certifying ID: the same content always hashes
  ## to the same ID, so peers independently verify identity. The content
  ## hash and fingerprint enter only when present, so papers without them
  ## keep their IDs.
  var text = title & "\n"
  for a in authors: text.add a & "\n"
  for c in citations: text.add c.paperId & "\n"
  if content.len > 0: text.add "content " & content & "\n"
  for r in references:
    text.add(if r.doi.len > 0: "ref doi:" & r.doi.toLowerAscii else: "ref text:" & r.text)
    text.add "\n"
  for a in artifacts: text.add "artifact " & a.address & " " & a.name & "\n"
  if print.len > 0: text.add "print " & print & "\n"
  $secureHash(text)

proc contentHash*(manuscript: string): string =
  ## The content hash of a manuscript's text (what co-authors sign off).
  $secureHash(manuscript)

proc makePaper*(title: string; authors: seq[string];
                citations: seq[Citation];
                fee = defaultFee; content = "";
                references: seq[Reference] = @[];
                artifacts: seq[Artifact] = @[]; print = ""): Paper =
  ## Build a Paper with its self-certifying ID (the hash covers title +
  ## authors + citations + content hash, so the same content always yields
  ## the same node).
  Paper(id: paperHash(title, authors, citations, content, references, artifacts, print),
        title: title, authors: authors, citations: citations, fee: fee,
        content: content, references: references, artifacts: artifacts, print: print)

# -- validation ---------------------------------------------------------------
proc edgesOf*(l: Ledger; p: Paper): seq[PaperId] =
  ## The DAG papers `p` cites: its citations, and its references whose DOI
  ## is on the DAG now (a reference turns into an edge once imported).
  for c in p.citations:
    if c.paperId notin result: result.add c.paperId
  for r in p.references:
    if r.doi.len > 0:
      let pid = l.genesisDoi.getOrDefault(r.doi.toLowerAscii)
      if pid.len > 0 and pid notin result: result.add pid

proc hasReviewedPaper*(l: Ledger): bool =
  ## True once a paper has gone through review (imports do not count).
  for _, p in l.papers:
    if not p.imported: return true

proc lockedFees*(l: Ledger; id: string; skip: PaperId = ""): int =
  ## Fees reserved for `id`'s papers under review (as first author): paid
  ## on acceptance, so they cannot be spent in the meantime.
  for reg in l.pending:
    if reg.paper.id != skip and reg.paper.authors.len > 0 and
       reg.paper.authors[0] == id:
      result += reg.paper.fee + reg.extraFee

proc available*(l: Ledger; id: string; skip: PaperId = ""): int =
  ## A balance minus the fees it has reserved (`skip`: a paper not to count,
  ## e.g. the version a revision replaces).
  l.balances.getOrDefault(id, 0) - l.lockedFees(id, skip)

proc normTitle(t: string): string =
  for c in t:
    if c.isAlphaNumeric or ord(c) >= 0x80: result.add c.toLowerAscii

proc closedLike*(l: Ledger; p: Paper; skip: PaperId = ""): PaperId =
  ## The closed paper (declined, or withdrawn after reviews) that `p` is a
  ## lookalike of, the closest one; "" if none. The same text, a fingerprint
  ## at least `likePrint` alike, or the same title with an author in common.
  var best = -1.0
  for id, c in l.closed:
    if id == skip: continue
    var score = similarity(p.print, c.paper.print)
    if p.content.len > 0 and p.content == c.paper.content: score = 1.0
    if normTitle(p.title) == normTitle(c.paper.title) and
       p.authors.anyIt(it in c.paper.authors): score = max(score, likePrint)
    if score >= likePrint and score > best:
      best = score
      result = id

proc unchangedFrom*(p, old: Paper): bool =
  ## `p` is `old` again: the same text, or a fingerprint `samePrint` alike.
  (p.content.len > 0 and p.content == old.content) or similarity(p.print, old.print) >= samePrint

proc daysLeft(l: Ledger; until: int64): int64 = max(1'i64, (until - l.now + daySeconds - 1) div daySeconds)

proc validate*(l: Ledger; p: Paper; replacing: PaperId = ""; resubmitting: PaperId = ""): string =
  ## Check a paper against the DAG. Returns "" if valid, else an error.
  ## A lookalike of a declined paper is refused (it may come back once, as
  ## its resubmission: `resubmitting`).
  if p.title.len == 0: return "empty title"
  if p.authors.len == 0: return "no authors"
  if l.requireSignatures and p.content.len > 0 and p.print.len == 0:
    return "the paper carries no fingerprint of its text"
  if replacing.len == 0:
    let like = l.closedLike(p, resubmitting)
    if like.len > 0 and l.closed[like].declined:
      let c = l.closed[like]
      if c.final or c.resubmitted:
        return "this paper was declined in review and came back once already: " &
               "it cannot be submitted again"
      let wait = c.at + resubmitWaitDays * daySeconds
      return "this paper was declined in review (" & c.why & "): it can come back once, " &
             "answering the reviews, as its resubmission" &
             (if l.now < wait: ", in " & $l.daysLeft(wait) & " days" else: "")
  if p.citations.len == 0 and p.references.len == 0:
    return "no references (a paper must cite something)"
  if l.papers.hasKey(p.id): return "paper already registered"
  for c in p.citations:
    if not l.papers.hasKey(c.paperId):
      return "cites unregistered paper: " & c.paperId
  # at least one citation of a paper reviewed on the DAG; the first paper
  # (the inaugural whitepaper) is the only one exempt
  if l.hasReviewedPaper and not l.edgesOf(p).anyIt(not l.papers[it].imported):
    return "cites no paper reviewed on the DAG (at least one is required)"
  for i, a in p.authors:
    if a.validOrcid and not l.balances.hasKey(a):
      if i == 0: return "the first author pays the fee: they need a key, not an ORCID iD alone"
      continue                       # a co-author without a key (a consent covers them)
    if not l.balances.hasKey(a):
      return "author has no identity on the ledger: " & a
  if l.available(p.authors[0], replacing) < p.fee:
    return "insufficient coins: the fee is " & formatCoins(p.fee) & ", " &
           formatCoins(max(0, l.available(p.authors[0], replacing))) & " available (" &
           "fees of papers under review are reserved)"

## True if a paper with this ID is already on the DAG.
proc isCommitted*(l: Ledger; id: PaperId): bool = l.papers.hasKey(id)

proc citedBy*(l: Ledger; id: PaperId): seq[PaperId] =
  ## Papers that cite this one (the reverse edges -- the "impact" set).
  for pid, p in l.papers:
    if id in l.edgesOf(p):
      result.add pid

# -- revoked keys ----------------------------------------------------------------
proc isRevoked*(l: Ledger; key: string): bool =
  ## True once the key's revocation is on the ledger.
  l.revocations.hasKey(key)

proc recordRevocation*(l: var Ledger; r: Revocation) =
  ## Record a key's revocation (signed by that key). From now on the key
  ## declares, signs off and reviews nothing, and drops out of rings; what
  ## it signed before stays on the ledger. Repeating it changes nothing.
  if not r.valid:
    raise newException(LedgerError, "invalid revocation for " & r.key)
  if not l.revocations.hasKey(r.key):
    l.revocations[r.key] = r

# -- co-author sign-off --------------------------------------------------------
proc signoffText*(s: SignOff): string =
  ## The exact bytes a sign-off signs.
  result = "wkb-dag signoff\npaper " & s.paperId & "\nsigner " & s.signer
  if s.roles.len > 0: result.add "\nroles " & s.roles.join(",")

proc signSignoff*(id: Identity; paperId: PaperId; roles: seq[string] = @[]): SignOff =
  ## `id`'s consent to be an author of `paperId`, with their part in it.
  result = SignOff(paperId: paperId, signer: id.keyId, roles: roles)
  result.signature = id.sign(result.signoffText)

proc recordSignoff*(l: var Ledger; s: SignOff) =
  ## Record a co-author's sign-off. It must verify against the signer's
  ## key; with `requireSignatures`, that key must also be declared. A
  ## repeated sign-off is ignored. Sign-offs are recorded before the paper
  ## is submitted: they name a paper id, not a pending registration.
  if not verify(s.signer, s.signoffText, s.signature):
    raise newException(LedgerError, "sign-off signature does not verify")
  if l.isRevoked(s.signer):
    raise newException(LedgerError, "sign-off by a revoked key: " & s.signer)
  if l.requireSignatures and not l.declarations.hasKey(s.signer):
    raise newException(LedgerError, "sign-off key is not declared: " & s.signer)
  var list = l.signoffs.getOrDefault(s.paperId)
  if list.anyIt(it.signer == s.signer): return
  list.add s
  l.signoffs[s.paperId] = list

proc consentText*(c: Consent): string =
  ## The exact bytes a consent signs.
  "wkb-dag consent\npaper " & c.paperId & "\nauthor " & c.author &
    "\nattester " & c.attester & "\nbasis " & c.basis &
    (if c.due.len > 0: "\ndue " & c.due else: "")

proc signConsent*(id: Identity; paperId: PaperId; author, basis: string;
                  due = ""): Consent =
  ## `id` (an author) gives `author`'s consent to `paperId`, on `basis`.
  result = Consent(paperId: paperId, author: author, attester: id.keyId,
                   basis: basis, due: due)
  result.signature = id.sign(result.consentText)

proc recordConsent*(l: var Ledger; c: Consent) =
  ## Record a consent given for a co-author. Like a sign-off it names a
  ## paper id and comes before the paper; whether it counts is decided when
  ## the paper is submitted (`missingSignoffs`). A repeat for the same
  ## co-author is ignored.
  if c.basis notin ["outside", "deadline"]:
    raise newException(LedgerError, "consent basis must be outside or deadline")
  if c.basis == "deadline" and c.due.len == 0:
    raise newException(LedgerError, "a consent by deadline names the due date")
  if c.author == c.attester:
    raise newException(LedgerError, "an author signs off for themselves")
  if not (c.author.isKeyId or c.author.validOrcid):
    raise newException(LedgerError, "consent for neither a key nor an ORCID iD: " & c.author)
  if not verify(c.attester, c.consentText, c.signature):
    raise newException(LedgerError, "consent signature does not verify")
  if l.isRevoked(c.attester):
    raise newException(LedgerError, "consent by a revoked key: " & c.attester)
  if l.requireSignatures and not l.declarations.hasKey(c.attester):
    raise newException(LedgerError, "consent key is not declared: " & c.attester)
  var list = l.consents.getOrDefault(c.paperId)
  if list.anyIt(it.author == c.author): return
  list.add c
  l.consents[c.paperId] = list

proc missingSignoffs*(l: Ledger; p: Paper): seq[string] =
  ## Authors of `p` without a sign-off on its id, and without a consent
  ## given for them by another author who signed off. An author written as
  ## a name or an ORCID iD (no key) can never sign: they need a consent.
  let have = l.signoffs.getOrDefault(p.id)
  let given = l.consents.getOrDefault(p.id)
  for a in p.authors:
    if have.anyIt(it.signer == a): continue
    var covered = false
    for c in given:
      if c.author == a and c.attester != a and c.attester in p.authors and
         have.anyIt(it.signer == c.attester):
        covered = true
    if not covered: result.add a

# -- reviewer assignment by rule ----------------------------------------------
# The candidate set is a pure function of public ledger data at a given
# height: the founders, the authors of the first `height` committed papers,
# the paper itself and the seed. Every peer computes the same set, and
# anyone can verify it later from the registration's `height`.

# -- IDEBT: bounded trust from the founders along endorsements -------------------
# The design's reference algorithm (docs/design.org, "IDEBT"), on the DAG:
# the seeds are the founders, an agent is an ORCID iD (an undeclared
# identity is its own agent), its keys are the keys declared for it, and
# the trust edges are the endorsements in force. A fixed budget flows from
# the seeds and is split at every hop, so a clique of Sybils never holds
# more than the one honest endorsement that let it in. Integer parts of
# `trustUnit`, so every peer computes the same numbers exactly.

proc signEndorsement*(id: Identity; endorsed, issued: string; withdraw = false): Endorsement =
  result = Endorsement(endorser: id.keyId, endorsed: endorsed, issued: issued,
                       withdraw: withdraw)
  result.signature = id.sign("wkb-dag endorsement\nendorser " & result.endorser &
    "\nendorsed " & endorsed & "\nissued " & issued & "\nwithdraw " & $withdraw)

proc endorsementText*(e: Endorsement): string =
  "wkb-dag endorsement\nendorser " & e.endorser & "\nendorsed " & e.endorsed &
    "\nissued " & e.issued & "\nwithdraw " & $e.withdraw

proc recordEndorsement*(l: var Ledger; e: Endorsement) =
  ## Record an endorsement (or its withdrawal). Signed by the endorser,
  ## whose key is not revoked; not of oneself.
  if e.endorser == e.endorsed: raise newException(LedgerError, "one cannot endorse oneself")
  if not verify(e.endorser, e.endorsementText, e.signature):
    raise newException(LedgerError, "endorsement signature does not verify")
  if l.isRevoked(e.endorser): raise newException(LedgerError, "endorsement by a revoked key")
  if l.requireSignatures and not l.declarations.hasKey(e.endorser):
    raise newException(LedgerError, "the endorser's key is not declared")
  l.endorsements.add e

proc agentOf(l: Ledger; key: string): string =
  ## The agent behind a key: its declared ORCID iD, else the key itself.
  if l.declarations.hasKey(key): "orcid:" & l.declarations[key].orcid else: key

proc trustScores*(l: Ledger; upTo = -1): Table[string, int64] =
  ## IDEBT trust of every identity reached, from the first `upTo`
  ## endorsements (all with -1). The total never exceeds `trustUnit`.
  let n = if upTo < 0: l.endorsements.len else: min(upTo, l.endorsements.len)
  # the endorsements in force: the latest word of each endorser on each key
  var edges: Table[string, seq[string]]
  var state: Table[(string, string), bool]
  var authorHits, reviewerHits: CountTable[string]
  for i in 0 ..< n:
    let e = l.endorsements[i]
    if e.hit == 1: authorHits.inc e.endorsed; continue
    if e.hit == 2: reviewerHits.inc e.endorsed; continue
    state[(e.endorser, e.endorsed)] = not e.withdraw
  for (pair, active) in state.pairs:
    if active and not l.isRevoked(pair[0]) and not l.isRevoked(pair[1]):
      edges.mgetOrPut(pair[0], @[]).add pair[1]
  for k in edges.keys.toSeq:
    edges[k].sort()
  type Path = object
    chain: seq[string]
    ratio: int64
    primary: bool
  var paths: seq[Path]
  proc children(targets: seq[string]; parent: Path; budget: int64; res: var seq[Path]) =
    ## Split `budget` over the targets' agents, then over each agent's keys.
    var agents: OrderedTable[string, seq[string]]
    for t in targets:
      if t notin parent.chain and not l.isRevoked(t):
        agents.mgetOrPut(l.agentOf(t), @[]).add t
    if agents.len == 0: return
    let perAgent = budget div agents.len
    for _, keys in agents:
      for k in keys:
        # a key hit by a retraction gets less, and so passes on less; the
        # rest is gone (the total only shrinks)
        var ratio = (perAgent div keys.len) shr min(62, authorHitShift * authorHits[k])
        for _ in 1 .. reviewerHits[k]: ratio = ratio div 100 * reviewerHitKeep
        res.add Path(chain: parent.chain & k, ratio: ratio)
  # the setting node: expanded once into the seeds
  let root = Path(chain: @[], ratio: trustUnit)
  var seeds = l.founders
  seeds.sort()
  children(seeds, root, trustUnit * (100 - trustSelfShare) div 100, paths)
  var reached: seq[string]
  for depth in 1 .. trustMaxDepth:
    # each endpoint not yet expanded: its highest-ratio open path
    var best: OrderedTable[string, int]
    for i, p in paths:
      if p.primary or p.chain.len != depth or p.ratio < trustMinRatio: continue
      let endpoint = p.chain[^1]
      if endpoint in reached: continue
      if not best.hasKey(endpoint) or paths[best[endpoint]].ratio < p.ratio:
        best[endpoint] = i
    var expanding: seq[(string, int)]
    for endpoint, i in best: expanding.add (endpoint, i)
    expanding.sort()
    if expanding.len == 0: break
    for (endpoint, i) in expanding:
      reached.add endpoint
      let p = paths[i]
      let give = p.ratio * (100 - trustSelfShare) div 100
      var born: seq[Path]
      if edges.hasKey(endpoint): children(edges[endpoint], p, give, born)
      var given = 0'i64
      for c in born: given += c.ratio
      paths[i].ratio = p.ratio - given            # keeps SELF_SHARE (and any rest)
      paths[i].primary = true
      paths.add born
  for p in paths:
    if p.chain.len > 0:
      result[p.chain[^1]] = result.getOrDefault(p.chain[^1]) + p.ratio

proc eligiblePool*(l: Ledger; height: int; trustAt = -1): seq[string] =
  ## Identities with reviewing stake at `height`: founders and authors of
  ## the first `height` committed papers. On a signed ledger only key ids
  ## (names cannot sign). With a trust floor, only those whose IDEBT trust
  ## (from the first `trustAt` endorsements) reaches it. Sorted, no repeats.
  var pool = l.founders
  for i in 0 ..< min(height, l.order.len):
    let q = l.papers[l.order[i]]
    if q.imported: continue             # cited works' authors are not reviewers
    for a in q.authors:
      if a notin pool: pool.add a
  if l.requireSignatures: pool.keepItIf(it.isKeyId)
  if l.trustFloor > 0:
    let trust = l.trustScores(trustAt)
    pool.keepItIf(trust.getOrDefault(it) >= l.trustFloor)
  pool.sorted

proc keysOf*(l: Ledger; orcid: string): seq[string] =
  ## Every key declared for an ORCID iD (a person may hold several).
  for key, d in l.declarations:
    if d.orcid == orcid: result.add key

proc conflictsOf*(l: Ledger; p: Paper; height: int): seq[string] =
  ## Who may not review `p`: its authors and their co-authors on the first
  ## `height` committed papers. (Sign-offs need no entry: only an author's
  ## sign-off counts, and authors are already here.)
  result = p.authors
  for i in 0 ..< min(height, l.order.len):
    let other = l.papers[l.order[i]]
    if other.authors.anyIt(it in p.authors):
      for a in other.authors:
        if a notin result: result.add a
  # an author listed by ORCID iD (no key on the paper): every key declared
  # for that iD is in conflict too
  let listed = result
  for a in listed:
    if a.validOrcid:
      for k in l.keysOf(a):
        if k notin result: result.add k

proc fieldOf*(l: Ledger; p: Paper; height: int): seq[string] =
  ## The paper's field at `height`, by citation proximity: the authors of
  ## the papers it cites, and the authors of the papers that cite any of
  ## those too. Only the first `height` papers count, so the field (like
  ## the rest of a draw) is fixed once drawn.
  var known: seq[PaperId]
  for i in 0 ..< min(height, l.order.len): known.add l.order[i]
  var cited: seq[PaperId]
  for e in l.edgesOf(p):
    if e in known: cited.add e
  proc addAuthors(res: var seq[string]; q: Paper) =
    for a in q.authors:
      if a notin res: res.add a
  for e in cited: result.addAuthors(l.papers[e])
  for id in known:
    let q = l.papers[id]
    if q.id == p.id: continue
    for e in l.edgesOf(q):
      if e in cited and e in known:
        result.addAuthors(q)
        break

proc drawPool(l: Ledger; p: Paper; height: int; trustAt = -1): tuple[pool: seq[string]; byField: bool] =
  ## Who can be drawn: the eligible pool minus conflicts -- only the
  ## paper's field when that field alone reaches FIELD_MIN, else everyone.
  let conflicts = l.conflictsOf(p, height)
  var everyone: seq[string]
  for id in l.eligiblePool(height, trustAt):
    if id notin conflicts: everyone.add id
  if l.fieldMin > 0:
    let near = l.fieldOf(p, height)
    let field = everyone.filterIt(it in near)
    if field.len >= l.fieldMin: return (field, true)
  (everyone, false)

proc routedByField*(l: Ledger; p: Paper; height: int; trustAt = -1): bool =
  l.drawPool(p, height, trustAt).byField

proc drawOrder*(l: Ledger; p: Paper; seed: PaperId; height: int; trustAt = -1): seq[string] =
  ## The drawable pool (field or everyone, see `drawPool`) in draw order:
  ## each member ranked by hash(seed, member), so nobody (the author
  ## included) can steer the order, and an extension draw is simply the
  ## next members.
  var ranked: seq[(string, string)]
  for id in l.drawPool(p, height, trustAt).pool:
    ranked.add ($secureHash("wkb-dag draw\n" & seed & "\n" & id), id)
  ranked.sort()
  ranked.mapIt(it[1])

proc seats*(l: Ledger; reg: Registration): int =
  ## How many candidates the draw holds: K per draw and extension, and
  ## `minReviewers` more once a reviewer rejected it.
  l.drawSize * (1 + reg.extensions) + (if reg.contested: minReviewers else: 0)

proc drawSet(l: Ledger; reg: Registration): seq[string] =
  ## The candidates a registration's draw gives: the first `seats` of the
  ## order at its height, then, if that pool ran short, the next ones from
  ## each later pool it topped up from, appended (nobody drawn is displaced).
  let order = l.drawOrder(reg.paper, reg.seed, reg.height, reg.trustAt)
  let want = l.seats(reg)
  result = order[0 ..< min(order.len, want)]
  for t in reg.topUps:
    if result.len >= want: break
    for id in l.drawOrder(reg.paper, reg.seed, t.height, t.trustAt):
      if result.len >= want: break
      if id notin result: result.add id

proc topUp*(l: Ledger; reg: var Registration): bool =
  ## A draw short of its seats (a small network, a rejection's added
  ## seats) takes the next reviewers from today's pool, after the ones it
  ## has. True if it found any (a new window opens for them).
  if reg.candidates.len == 0 or reg.candidates.len >= l.seats(reg): return false
  var trial = reg
  trial.topUps.add (l.order.len, l.endorsements.len)
  let grown = l.drawSet(trial)
  if grown.len <= reg.candidates.len: return false
  reg.topUps = trial.topUps
  reg.candidates = grown
  reg.drawnAt = l.now
  true

proc drawCandidates*(l: Ledger; reg: var Registration): bool =
  ## Draw (or extend) the candidate set at the current height. False, and
  ## no candidates, while the pool after conflicts is below `drawMin`: the
  ## paper waits rather than going out with weak anonymity.
  if reg.seed.len == 0: reg.seed = reg.paper.id
  let height = if reg.candidates.len > 0 or reg.pinned: reg.height else: l.order.len
  if reg.candidates.len == 0 and not reg.pinned: reg.trustAt = l.endorsements.len
  let order = l.drawOrder(reg.paper, reg.seed, height, reg.trustAt)
  if order.len < l.drawMin:
    reg.candidates.setLen 0
    return false
  if reg.candidates.len == 0: reg.drawnAt = l.now     # the review window opens
  reg.height = height
  reg.candidates = l.drawSet(reg)
  discard l.topUp(reg)                                # short: today's pool too
  reg.byField = l.routedByField(reg.paper, height, reg.trustAt)
  true

proc verifyDraw*(l: Ledger; reg: Registration): bool =
  ## Recompute the candidate set from the registration's height, seed and
  ## extensions; true if it matches the one recorded.
  if reg.candidates.len == 0: return true
  reg.candidates == l.drawSet(reg)

proc extendDraw*(l: var Ledger; paperId: PaperId) =
  ## Too few candidates took the paper up: widen the set by another `K`
  ## from the same draw order. (The deadline that triggers this is the
  ## peers' policy; the extension itself is a ledger record.)
  for i in 0 ..< l.pending.len:
    if l.pending[i].paper.id == paperId:
      if l.pending[i].candidates.len == 0:
        raise newException(LedgerError, "not drawn yet (waiting for a larger pool)")
      inc l.pending[i].extensions
      discard l.drawCandidates(l.pending[i])
      l.pending[i].drawnAt = l.now                     # a new window opens
      return
  raise newException(LedgerError, "no pending registration for " & paperId)

proc reviewWindow*(l: Ledger): int64 =
  ## The review window in seconds (`reviewDays`, 21 days by default).
  int64(if l.reviewDays > 0: l.reviewDays else: defaultReviewDays) * daySeconds

proc reviewDue*(reg: Registration; l: Ledger): int64 =
  ## When the current review window closes; 0 while the paper waits for a
  ## pool (no window yet).
  if reg.candidates.len == 0: 0'i64 else: reg.drawnAt + l.reviewWindow

proc rejecters*(reg: Registration): seq[string] =
  ## The reviewers whose rejection stands: they rejected a version that
  ## counts (see `countFrom`) and have not accepted one since.
  for r in reg.previous[min(reg.countFrom, reg.previous.len) .. ^1] & reg.reviews:
    if r.verdict == rvReject:
      if r.reviewerId notin result: result.add r.reviewerId
    elif r.verdict == rvAccept:
      result.keepItIf(it != r.reviewerId)

proc acceptancesNeeded*(l: Ledger; reg: Registration): int =
  ## `minReviewers`, and two more per standing rejection; a resubmission
  ## starts with one standing (it answers a decline).
  result = minReviewers + 2 * reg.rejecters.len
  if reg.resubmits.len > 0: result = max(result, minReviewers + 2)

proc acceptances*(reg: Registration): int =
  ## Distinct reviewers accepting the version under review.
  var seen: seq[string]
  for r in reg.reviews:
    if r.verdict == rvAccept and r.reviewerId notin seen: seen.add r.reviewerId
  seen.len

proc whyDecline*(l: Ledger; reg: Registration): string =
  ## Why the paper is declined now ("" while it is not): two reviewers'
  ## rejections stand; or, after a rejection, the version under review can
  ## no longer reach its acceptances (counting every seat not yet reviewed
  ## as one) and it was already revised once since (or is a resubmission),
  ## or its window closed without that revision.
  if reg.rejecters.len >= 2: return "two reviewers rejected it"
  if not reg.contested: return ""
  let needed = l.acceptancesNeeded(reg)
  let open = max(0, l.seats(reg) - reg.reviews.len)
  if reg.acceptances + open >= needed: return ""
  if reg.resubmits.len > 0 or reg.revision > reg.contestRevision:
    return "after a rejection, the next round fell short of " & $needed & " acceptances"
  if reg.candidates.len > 0 and l.now >= reg.reviewDue(l):
    return "after a rejection, short of " & $needed & " acceptances and not revised in time"
  ""

proc close(l: var Ledger; i: int; declined: bool; why: string) =
  ## Take pending paper `i` out of review into `closed`.
  let reg = l.pending[i]
  l.closed[reg.paper.id] = Closed(paper: reg.paper, seed: reg.seed, height: reg.height,
    trustAt: reg.trustAt, at: l.now, reviews: reg.previous & reg.reviews,
    history: reg.history, revision: reg.revision, declined: declined, why: why,
    final: declined and reg.resubmits.len > 0)
  l.pending.delete i

proc declineDue*(l: var Ledger): seq[PaperId] =
  ## Decline every pending paper `whyDecline` names (run as time passes:
  ## a window closing is no record of its own). Returns their ids.
  var i = l.pending.len - 1
  while i >= 0:
    let why = l.whyDecline(l.pending[i])
    if why.len > 0:
      result.add l.pending[i].paper.id
      l.close(i, declined = true, why)
    dec i

proc whyNotExtend*(l: Ledger; paperId: PaperId): string =
  ## "" when the draw of `paperId` may widen now: it is pending and drawn,
  ## its review window has closed, and it has fewer than `minReviewers`
  ## reviews. Otherwise why not. (The rule `dag-extend` records obey, so
  ## any author's editor may post one when the deadline passes: a second
  ## one finds the new window open and is refused.)
  for reg in l.pending:
    if reg.paper.id != paperId: continue
    if reg.candidates.len == 0: return "not drawn yet (waiting for a larger pool)"
    if reg.reviews.len >= l.acceptancesNeeded(reg): return "it has its reviews"
    if l.now < reg.reviewDue(l): return "the review window is still open"
    return ""
  "no pending registration for " & paperId

proc candidatesOf*(l: Ledger; paperId: PaperId): seq[string] =
  ## The current candidate set of a pending paper (empty: waiting, or
  ## not pending).
  for reg in l.pending:
    if reg.paper.id == paperId: return reg.candidates

proc queue*(l: var Ledger; p: Paper) =
  ## Add a paper to `pending` without validation (a peer relaying a
  ## submission it already checked), drawing candidates when `byRule`.
  var reg = Registration(paper: p, seed: p.id)
  let like = l.closedLike(p)
  if like.len > 0 and not l.closed[like].declined:
    # a lookalike of a paper withdrawn after reviews: the same draw (no
    # reviewer shopping), its reviews kept as history, nothing counted
    let c = l.closed[like]
    reg.seed = c.seed; reg.height = c.height; reg.trustAt = c.trustAt; reg.pinned = true
    reg.previous = c.reviews; reg.countFrom = c.reviews.len
    reg.history = c.history & c.paper.id
  if l.byRule: discard l.drawCandidates(reg)
  l.pending.add reg

# -- registration lifecycle ---------------------------------------------------
proc submit*(l: var Ledger; p: Paper) =
  ## Queue a paper for review. Raises LedgerError if it does not validate
  ## (empty fields, unregistered citations, duplicate ID, ...), or, with
  ## `requireSignatures`, if any author has not signed off on this id.
  let err = l.validate(p)
  if err.len > 0: raise newException(LedgerError, err)
  if l.requireSignatures:
    let missing = l.missingSignoffs(p)
    if missing.len > 0:
      raise newException(LedgerError, "missing sign-off from " & missing.join(", "))
  l.queue(p)

proc revisionText*(r: Revision): string =
  ## The exact bytes a revision signs.
  "wkb-dag revision\nold " & r.old & "\nnew " & r.paper.id & "\nresponse " & r.response

proc signRevision*(id: Identity; old: PaperId; paper: Paper; response = ""): Revision =
  result = Revision(old: old, paper: paper, response: response, signer: id.keyId)
  result.signature = id.sign(result.revisionText)

proc revise*(l: var Ledger; r: Revision) =
  ## Replace a pending paper with its revision. The draw stays (same seed,
  ## height, candidates, extensions), so the same anonymous reviewers see
  ## the new version under the same link tags; the reviews so far move to
  ## `previous`, and the new version is reviewed afresh. Refused unless it
  ## is signed by an author of the old version, keeps the same authors,
  ## validates as a paper, and (with `requireSignatures`) every author
  ## signed off the new version.
  var i = -1
  for k, reg in l.pending:
    if reg.paper.id == r.old: i = k
  if i < 0: raise newException(LedgerError, "no pending paper " & r.old)
  let old = l.pending[i].paper
  if r.signer notin old.authors:
    raise newException(LedgerError, "a revision must come from one of the authors")
  if l.pending[i].resubmits.len > 0:
    raise newException(LedgerError, "a resubmission is not revised: it is accepted or declined as it is")
  if l.pending[i].contested and l.pending[i].revision > l.pending[i].contestRevision:
    raise newException(LedgerError, "it was revised once after the rejection already")
  if r.paper.content.len > 0 and r.paper.content == old.content:
    raise newException(LedgerError, "the revision is the same text")
  if not verify(r.signer, r.revisionText, r.signature):
    raise newException(LedgerError, "revision signature does not verify")
  if l.isRevoked(r.signer):
    raise newException(LedgerError, "revision by a revoked key")
  if r.paper.authors.sorted != old.authors.sorted:
    raise newException(LedgerError, "a revision keeps the same authors")
  let err = l.validate(r.paper, replacing = r.old)
  if err.len > 0: raise newException(LedgerError, err)
  if l.requireSignatures:
    let missing = l.missingSignoffs(r.paper)
    if missing.len > 0:
      raise newException(LedgerError, "missing sign-off from " & missing.join(", "))
  l.pending[i].history.add old.id
  l.pending[i].previous.add l.pending[i].reviews
  l.pending[i].reviews.setLen 0
  l.pending[i].responses.add r.response
  inc l.pending[i].revision
  l.pending[i].paper = r.paper
  if l.pending[i].candidates.len > 0:
    l.pending[i].drawnAt = l.now           # the reviewers get a new window

type
  Resubmission* = object
    ## A declined paper coming back once, answering its reviews, at least
    ## `resubmitWaitDays` after the decline: the same draw (the same
    ## reviewers, the rejecter included), `minReviewers` + 2 acceptances of
    ## `minReviewers` more seats, one round, no revision.
    old*: PaperId               ## the declined paper
    paper*: Paper
    response*: string           ## archive address of the response to the reviews
    signer*: string
    signature*: string

proc resubmissionText*(r: Resubmission): string =
  "wkb-dag resubmission\nold " & r.old & "\nnew " & r.paper.id & "\nresponse " & r.response

proc signResubmission*(id: Identity; old: PaperId; paper: Paper; response = ""): Resubmission =
  result = Resubmission(old: old, paper: paper, response: response, signer: id.keyId)
  result.signature = id.sign(result.resubmissionText)

proc whyNotResubmit*(l: Ledger; old: PaperId): string =
  ## "" when declined paper `old` may come back now, else why not.
  if not l.closed.hasKey(old) or not l.closed[old].declined: return "not a declined paper: " & old
  let c = l.closed[old]
  if c.final or c.resubmitted: return "it came back once already"
  let wait = c.at + resubmitWaitDays * daySeconds
  if l.now < wait: return "it can come back " & $resubmitWaitDays & " days after the decline, in " &
                          $l.daysLeft(wait) & " days"
  ""

proc resubmit*(l: var Ledger; r: Resubmission) =
  ## Bring a declined paper back (see `Resubmission`). Refused unless
  ## `whyNotResubmit` allows it, it is signed by an author, keeps the same
  ## authors, is not the declined text again, validates, and (with
  ## `requireSignatures`) every author signed off.
  let why = l.whyNotResubmit(r.old)
  if why.len > 0: raise newException(LedgerError, why)
  let c = l.closed[r.old]
  if r.signer notin c.paper.authors:
    raise newException(LedgerError, "a resubmission must come from one of the authors")
  if not verify(r.signer, r.resubmissionText, r.signature):
    raise newException(LedgerError, "resubmission signature does not verify")
  if l.isRevoked(r.signer):
    raise newException(LedgerError, "resubmission by a revoked key")
  if r.paper.authors.sorted != c.paper.authors.sorted:
    raise newException(LedgerError, "a resubmission keeps the same authors")
  if r.paper.unchangedFrom(c.paper):
    raise newException(LedgerError, "it is unchanged since it was declined")
  let err = l.validate(r.paper, resubmitting = r.old)
  if err.len > 0: raise newException(LedgerError, err)
  if l.requireSignatures:
    let missing = l.missingSignoffs(r.paper)
    if missing.len > 0:
      raise newException(LedgerError, "missing sign-off from " & missing.join(", "))
  var reg = Registration(paper: r.paper, seed: c.seed, height: c.height, trustAt: c.trustAt,
                         pinned: true, contested: true, resubmits: r.old,
                         previous: c.reviews, countFrom: c.reviews.len,
                         history: c.history & c.paper.id, revision: c.revision + 1,
                         responses: @[r.response])
  reg.contestRevision = reg.revision
  let a = r.paper.authors[0]
  reg.extraFee = max(0, min(r.paper.fee * reviewerShare div 100, l.available(a) - r.paper.fee))
  if l.byRule: discard l.drawCandidates(reg)
  l.closed[r.old].resubmitted = true
  l.pending.add reg

proc historyText*(paperId: PaperId; address: string; publication = ""): string =
  result = "wkb-dag history\npaper " & paperId & "\ndocument " & address
  if publication.len > 0: result.add "\npublication " & publication

proc recordHistory*(l: var Ledger; paperId: PaperId; address, signer, signature: string;
                    publication = "") =
  ## Append the review history to an accepted paper: a document with the
  ## reviewers' comments and the authors' responses of every round, and
  ## optionally the published object (the text with that history at its
  ## end), from one of its authors. It is re-issued as reviewers claim
  ## their pseudonyms, so their names appear: the latest one counts.
  if not l.isCommitted(paperId):
    raise newException(LedgerError, "history is for accepted papers")
  if signer notin l.papers[paperId].authors:
    raise newException(LedgerError, "the history comes from one of the authors")
  if not verify(signer, historyText(paperId, address, publication), signature):
    raise newException(LedgerError, "history signature does not verify")
  l.histories[paperId] = address
  if publication.len > 0: l.publications[paperId] = publication

proc claimText*(paperId: PaperId; tag, key: string): string =
  "wkb-dag claim\npaper " & paperId & "\ntag " & tag & "\nkey " & key

proc claimReview*(l: var Ledger; paperId: PaperId; tag, key, proof, signature: string) =
  ## A reviewer of a published paper claims their pseudonym: `proof` shows
  ## the link tag comes from the ring key `key` declared, `signature` that
  ## `key` itself makes the claim. Pays the held share to `key` and records
  ## who the reviewer was. Refused before publication, for a tag that holds
  ## nothing, or twice.
  let slot = paperId & "|" & tag
  if not l.isCommitted(paperId):
    raise newException(LedgerError, "pseudonyms are claimed once the paper is published")
  if not l.heldReviews.hasKey(slot):
    raise newException(LedgerError, "nothing held for this pseudonym on this paper")
  if not l.declarations.hasKey(key) or l.declarations[key].ring.len == 0:
    raise newException(LedgerError, "the claiming key has no declared ring key")
  if not verify(key, claimText(paperId, tag, key), signature):
    raise newException(LedgerError, "claim signature does not verify")
  var ok = false
  try:
    ok = verifyTag(parseRingKey(l.declarations[key].ring), parseTag(tag),
                   l.seeds.getOrDefault(paperId), claimText(paperId, tag, key), proof)
  except RingError:
    ok = false
  if not ok: raise newException(LedgerError, "the pseudonym is not this key's")
  l.balances[key] = l.balances.getOrDefault(key, 0) + l.heldReviews[slot]
  l.heldReviews.del slot
  l.revealed[slot] = key

proc signClaim*(id: Identity; paperId, seed: PaperId; tag: string):
    tuple[proof, signature: string] =
  ## The claim of our pseudonym `tag` on a published paper (draw seed `seed`).
  let ctx = claimText(paperId, tag, id.keyId)
  (id.proveTag(seed, ctx), id.sign(ctx))

proc withdrawText*(paperId: PaperId): string = "wkb-dag withdraw\npaper " & paperId

proc signWithdrawal*(id: Identity; paperId: PaperId): string =
  id.sign(withdrawText(paperId))

proc withdraw*(l: var Ledger; paperId: PaperId; signer, signature: string) =
  ## An author takes a paper out of review: it leaves `pending`, its
  ## reserved fee is released, nobody is charged or paid. Any author may
  ## (consent can be withdrawn by any of them); the record stays on the log.
  var i = -1
  for k, reg in l.pending:
    if reg.paper.id == paperId: i = k
  if i < 0: raise newException(LedgerError, "no paper under review: " & paperId)
  if signer notin l.pending[i].paper.authors:
    raise newException(LedgerError, "only an author can withdraw a paper")
  if not verify(signer, withdrawText(paperId), signature):
    raise newException(LedgerError, "withdrawal signature does not verify")
  l.withdrawn.add paperId
  let reg = l.pending[i]
  if reg.contested:                        # after a rejection: a decline
    l.close(i, declined = true, "withdrawn after a reviewer rejected it")
  elif reg.previous.len + reg.reviews.len > 0:
    l.close(i, declined = false, "withdrawn")   # a lookalike goes back to this draw
  else:
    l.pending.delete i

# -- preprints -------------------------------------------------------------------
proc isPreprint*(l: Ledger; id: PaperId): bool =
  ## True if this paper id was posted as a preprint.
  l.preprints.hasKey(id)

proc recentPreprints*(l: Ledger; firstAuthor: string): int =
  ## Preprints `firstAuthor` posted (as first author) in the last 30 days.
  for id in l.preprintOrder:
    let pp = l.preprints[id]
    if pp.paper.authors[0] == firstAuthor and pp.at > l.now - monthSeconds:
      inc result

proc validatePreprint*(l: Ledger; p: Paper): string =
  ## Check a preprint. Returns "" if it can be posted, else why not. Unlike
  ## a submission it needs no DAG citation, but every author must have
  ## signed off (with `requireSignatures`), and the first author pays
  ## `preprintFee` and posts at most `preprintsPerMonth` in 30 days.
  if p.title.len == 0: return "empty title"
  if p.authors.len == 0: return "no authors"
  if p.content.len == 0: return "a preprint carries the hash of its text"
  if l.preprints.hasKey(p.id): return "already posted as a preprint"
  if l.papers.hasKey(p.id): return "already on the DAG, reviewed"
  if l.requireSignatures and p.content.len > 0 and p.print.len == 0:
    return "the paper carries no fingerprint of its text"
  let like = l.closedLike(p)
  if like.len > 0 and l.closed[like].declined:
    return "this paper was declined in review: it cannot be posted as a preprint"
  for c in p.citations:
    if not l.papers.hasKey(c.paperId) and not l.preprints.hasKey(c.paperId):
      return "cites unregistered paper: " & c.paperId
  for i, a in p.authors:
    if a.validOrcid and not l.balances.hasKey(a):
      if i == 0: return "the first author pays the fee: they need a key, not an ORCID iD alone"
      continue                       # a co-author without a key (a consent covers them)
    if not l.balances.hasKey(a):
      return "author has no identity on the ledger: " & a
    if l.isRevoked(a): return "author key is revoked: " & a
  if l.requireSignatures:
    let missing = l.missingSignoffs(p)
    if missing.len > 0: return "missing sign-off from " & missing.join(", ")
  if l.recentPreprints(p.authors[0]) >= preprintsPerMonth:
    return "at most " & $preprintsPerMonth & " preprints in 30 days"
  if l.available(p.authors[0]) < preprintFee:
    return "insufficient coins: a preprint costs " & formatCoins(preprintFee) & ", " &
           formatCoins(max(0, l.available(p.authors[0]))) & " available"

proc postPreprint*(l: var Ledger; p: Paper; publication = "") =
  ## Post a paper as a preprint: the first author pays `preprintFee` to the
  ## treasury (faucet coins first), and the paper is recorded with the
  ## ledger's time. Raises LedgerError if it does not validate.
  let err = l.validatePreprint(p)
  if err.len > 0: raise newException(LedgerError, err)
  let a = p.authors[0]
  l.balances[a] = l.balances[a] - preprintFee
  if l.feeCredit.hasKey(a):
    let left = max(0, l.feeCredit[a] - preprintFee)
    if left == 0: l.feeCredit.del a else: l.feeCredit[a] = left
  l.balances[treasuryId] = l.balances.getOrDefault(treasuryId, 0) + preprintFee
  l.preprints[p.id] = Preprint(paper: p, at: l.now, publication: publication)
  l.preprintOrder.add p.id

proc hasStake*(l: Ledger; identity: string): bool =
  ## Anti-gaming: a reviewer must be a founding member or an author of a
  ## committed paper. A coin balance is NOT stake: the faucet gives every
  ## new identity coins, so counting balances would let three fresh
  ## identities commit a paper together.
  ## Imported works do not count: their authors did not go through review.
  if identity in l.founders: return true
  for _, p in l.papers:
    if not p.imported and identity in p.authors: return true
  false

# -- identities: ORCID declarations, signed reviews ----------------------------
proc recordDeclaration*(l: var Ledger; d: Declaration) =
  ## Record "this ORCID iD controls this key". The declaration must be
  ## signed by the key; a key cannot be re-declared for another ORCID iD,
  ## nor declared once revoked.
  if not d.valid:
    raise newException(LedgerError, "invalid declaration for " & d.orcid)
  if l.declarations.hasKey(d.key) and l.declarations[d.key].orcid != d.orcid:
    raise newException(LedgerError, "key already declared for another ORCID iD")
  if l.isRevoked(d.key):
    raise newException(LedgerError, "this key is revoked: " & d.key)
  l.declarations[d.key] = d
  # coins held for this ORCID iD (cited as an author of imported works)
  if l.held.getOrDefault(d.orcid, 0) > 0:
    l.balances[d.key] = l.balances.getOrDefault(d.key, 0) + l.held[d.orcid]
    l.held.del d.orcid

proc orcidOf*(l: Ledger; key: string): string =
  ## The ORCID iD a key is declared for, or "".
  if l.declarations.hasKey(key): l.declarations[key].orcid else: ""

proc isSelfCitation*(l: Ledger; citing: Paper; key, orcid: string): bool =
  ## Whether a cited author (`key` and/or `orcid`, either may be "") is also
  ## an author of `citing`: the same key, or a key declared for the same
  ## ORCID iD (a person may hold several keys).
  if key.len > 0 and key in citing.authors: return true
  let o = if orcid.len > 0: orcid else: l.orcidOf(key)
  if o.len == 0: return false
  for a in citing.authors:
    if l.orcidOf(a) == o: return true
  false

proc resolveAuthor*(l: Ledger; author: string): string =
  ## An author entry as written ("Alice Smith (0000-0002-1825-0097)", or a
  ## bare ORCID iD) resolved to the key declared for that ORCID iD; the
  ## entry unchanged when it has no ORCID iD or no declared key.
  let orcid = findOrcid(author)
  if orcid.len > 0:
    let keys = l.keysOf(orcid)
    if keys.len > 0: return keys[0]
  author

proc resolveAuthors*(l: Ledger; authors: seq[string]): seq[string] =
  for a in authors: result.add l.resolveAuthor(a)

proc commentsText(r: Review): string =
  ## The comments' address and sealed keys, and the reproduction
  ## attestation, when there are any (so reviews without them sign the
  ## same bytes as before).
  if r.reproduced.len > 0: result.add "\nreproduced " & r.reproduced
  if r.commentsRef.len > 0:
    result = "\ncomments " & r.commentsRef
    for k in r.commentsKeys: result.add "\nkey " & k

proc reviewText*(r: Review): string =
  ## The exact bytes a review signs.
  "wkb-dag review\npaper " & r.paperId & "\nreviewer " & r.reviewerId &
    "\nverdict " & $r.verdict & "\ncomment " & r.comment & r.commentsText

proc sealCommentsKey*(authors: seq[string]; fileKey: string): seq[string] =
  ## The comments' file key sealed to each author's key (hex), in author
  ## order; "" for an author written as a name. Only the authors can open
  ## the reviewed document; the archives and the other reviewers cannot.
  for a in authors:
    if a.isKeyId:
      var h = ""
      for c in seal(a, fileKey): h.add ord(c).toHex(2).toLowerAscii
      result.add h
    else:
      result.add ""

proc openCommentsKey*(id: Identity; p: Paper; r: Review): string =
  ## The comments' file key, for an author of `p`; raises IdentityError if
  ## we are not among them or the key does not open.
  let i = p.authors.find(id.keyId)
  if i < 0 or i >= r.commentsKeys.len or r.commentsKeys[i].len == 0:
    raise newException(IdentityError, "the comments are not sealed to this key")
  var sealed = ""
  let h = r.commentsKeys[i]
  try:
    for k in countup(0, h.len - 2, 2): sealed.add char(parseHexInt(h[k .. k + 1]))
  except ValueError:
    raise newException(IdentityError, "malformed sealed key")
  id.open(sealed)

proc signReview*(id: Identity; paperId: PaperId; verdict: ReviewVerdict;
                 comment = ""): Review =
  ## A review signed by `id`; the reviewer is its key id.
  result = Review(paperId: paperId, reviewerId: id.keyId, verdict: verdict,
                  comment: comment)
  result.signature = id.sign(result.reviewText)

proc ringReviewText*(r: Review): string =
  ## The exact bytes a ring review signs (no reviewer: the tag is the
  ## pseudonym, and comes out of the signature).
  "wkb-dag ring review\npaper " & r.paperId & "\nverdict " & $r.verdict &
    "\nring " & $r.ringSize & "\ncomment " & r.comment & r.commentsText

proc ringOf*(l: Ledger; reg: Registration; n: int): seq[RingPoint] =
  ## The ring for the first `n` candidates: their declared ring keys, in
  ## draw order. A candidate without a declared ring key is left out (and
  ## so cannot review anonymously).
  for c in reg.candidates[0 ..< min(n, reg.candidates.len)]:
    if l.declarations.hasKey(c) and l.declarations[c].ring.len > 0 and
       not l.isRevoked(c):
      try: result.add parseRingKey(l.declarations[c].ring)
      except RingError: discard

proc findPending(l: Ledger; paperId: PaperId): int =
  for i, reg in l.pending:
    if reg.paper.id == paperId: return i
  -1

proc signRingReview*(l: Ledger; id: Identity; paperId: PaperId;
                     verdict: ReviewVerdict; comment = ""): Review =
  ## An anonymous review: signed as one of the paper's current candidates.
  ## The reviewer id is the link tag, the same for every review this key
  ## makes of this paper (and of its revisions), unlinkable elsewhere.
  let i = l.findPending(paperId)
  if i < 0: raise newException(LedgerError, "no pending registration for " & paperId)
  let reg = l.pending[i]
  if reg.candidates.len == 0:
    raise newException(LedgerError, "not drawn yet: the pool is too small")
  result = Review(paperId: paperId, verdict: verdict, comment: comment,
                  ringSize: reg.candidates.len)
  let ring = l.ringOf(reg, result.ringSize)
  try:
    let sig = id.ringSign(ring, reg.seed, result.ringReviewText)
    result.reviewerId = sig.tagId
    result.signature = sig.encode
  except IdentityError as e:
    raise newException(LedgerError,
      "cannot sign anonymously (" & e.msg & "): are you a candidate, with a declared ring key?")

proc checkRingReview(l: Ledger; reg: Registration; r: Review) =
  ## Raises LedgerError unless `r` is ring-signed by one of the first
  ## `r.ringSize` candidates (an extension only appends candidates, so a
  ## review signed before one still verifies).
  if not l.byRule:
    raise newException(LedgerError, "ring reviews need reviewers drawn by rule")
  if r.ringSize > reg.candidates.len:
    raise newException(LedgerError, "ring larger than the candidate set")
  let sig =
    try: decodeRingSignature(r.signature)
    except RingError: raise newException(LedgerError, "malformed ring signature")
  if r.reviewerId != sig.tagId:
    raise newException(LedgerError, "reviewer is not the signature's link tag")
  if not ringVerify(l.ringOf(reg, r.ringSize), reg.seed, r.ringReviewText, sig):
    raise newException(LedgerError, "ring signature does not verify")

proc checkIdentifiedReview(l: Ledger; reg: Registration; r: Review) =
  if l.isRevoked(r.reviewerId):
    raise newException(LedgerError, "review by a revoked key: " & r.reviewerId)
  if l.requireSignatures:
    if not l.declarations.hasKey(r.reviewerId):
      raise newException(LedgerError, "reviewer key is not declared: " & r.reviewerId)
    if not verify(r.reviewerId, r.reviewText, r.signature):
      raise newException(LedgerError, "review signature does not verify")
  if not l.hasStake(r.reviewerId):
    raise newException(LedgerError,
      "reviewer has no stake (no committed papers, no balance): " & r.reviewerId)
  if r.reviewerId in reg.paper.authors:
    raise newException(LedgerError, "cannot review your own paper")
  if l.byRule and r.reviewerId notin reg.candidates:
    raise newException(LedgerError,
      if reg.candidates.len == 0: "not drawn yet: the pool is too small"
      else: "not a candidate for this paper: " & r.reviewerId)

proc addReview*(l: var Ledger; paperId: PaperId; r: Review) =
  ## Record a review on a pending paper. An identified review is refused if
  ## the reviewer has no stake, wrote the paper, or (`byRule`) is not a
  ## candidate; with `requireSignatures`, also if not signed by a declared
  ## key. A ring review (`ringSize > 0`) is refused unless its ring
  ## signature verifies over the candidates. Either kind is refused as a
  ## duplicate: same reviewer id, or for ring reviews the same link tag.
  let i = l.findPending(paperId)
  if i < 0: raise newException(LedgerError, "no pending registration for " & paperId)
  if r.ringSize > 0: l.checkRingReview(l.pending[i], r)
  else: l.checkIdentifiedReview(l.pending[i], r)
  for existing in l.pending[i].reviews:
    if existing.reviewerId == r.reviewerId:
      raise newException(LedgerError, "duplicate review from " & r.reviewerId)
  l.pending[i].reviews.add r
  if r.verdict == rvReject and not l.pending[i].contested:
    # the first rejection: more seats, a higher bar, a new window
    l.pending[i].contested = true
    l.pending[i].contestRevision = l.pending[i].revision
    let p = l.pending[i].paper
    l.pending[i].extraFee = max(0, min(p.fee * reviewerShare div 100,
                                       l.available(p.authors[0])))
    if l.pending[i].candidates.len > 0:
      discard l.drawCandidates(l.pending[i])
      l.pending[i].drawnAt = l.now
  let why = l.whyDecline(l.pending[i])
  if why.len > 0: l.close(i, declined = true, why)

proc acceptCount*(reg: Registration): int =
  ## How many reviews carry an accepting verdict.
  for r in reg.reviews:
    if r.verdict == rvAccept: inc result

proc reproducedCount*(reg: Registration): tuple[yes, no: int] =
  ## How many reviews of the current version attest a reproduction (and how
  ## many attempted it and failed). Not yet weighted into acceptance.
  for r in reg.reviews:
    if r.reproduced == "yes": inc result.yes
    elif r.reproduced == "no": inc result.no

proc readyToCommit*(l: Ledger; reg: Registration): bool =
  ## True once enough DISTINCT reviewers accepted the version under review
  ## (`acceptancesNeeded`: `minReviewers`, two more per standing rejection).
  reg.rejecters.len < 2 and reg.acceptances >= l.acceptancesNeeded(reg)

proc apportion*(total: int; weights: openArray[int]): seq[int] =
  ## Split `total` coins in proportion to `weights` by largest remainder:
  ## each gets the whole part of their quota, and the coins left go one by
  ## one to the largest fractional parts (ties: earlier first). Nothing is
  ## lost, and nobody is more than one coin from their exact quota.
  result = newSeq[int](weights.len)
  var sum = 0
  for w in weights: sum += w
  if sum == 0 or total <= 0: return
  var given = 0
  var rems: seq[(int, int)]                # (remainder, -index) to sort
  for i, w in weights:
    result[i] = total * w div sum
    given += result[i]
    rems.add (total * w mod sum, -i)
  rems.sort(SortOrder.Descending)
  for k in 0 ..< total - given:
    inc result[-rems[k][1]]

proc authorShares*(n, share: int): seq[int] =
  ## How a cited paper's share is split between its `n` authors: half to
  ## the first and last authors (a quarter each), half among the authors in
  ## between. One author takes it all; two split it evenly. Apportioned by
  ## largest remainder, so the whole share is paid out.
  if n == 0: return @[]
  if n == 1: return @[share]
  if n == 2: return apportion(share, [1, 1])
  # ends 1/4 each, middles 1/(2(n-2)) each: weights n-2 and 2 (times 4(n-2))
  var weights = newSeq[int](n)
  for i in 0 ..< n: weights[i] = if i == 0 or i == n - 1: n - 2 else: 2
  apportion(share, weights)

proc commit*(l: var Ledger; reg: var Registration) =
  ## Accept a paper onto the DAG: burn the fee from the first author, split
  ## it between the cited authors and every reviewer who completed a review
  ## (any verdict but abstain: paying only acceptances would bias reviewers
  ## towards accepting), and drop the pending registration. Raises
  ## LedgerError on too few acceptances.
  if not l.readyToCommit(reg):
    raise newException(LedgerError,
      "not enough acceptances: " & $reg.acceptances & "/" & $l.acceptancesNeeded(reg))
  let p = reg.paper
  let charged = p.fee + reg.extraFee                 # the added seats are paid too
  l.balances[p.authors[0]] = l.balances.getOrDefault(p.authors[0], 0) - charged
  if l.feeCredit.hasKey(p.authors[0]):             # faucet coins are spent first
    let left = max(0, l.feeCredit[p.authors[0]] - charged)
    if left == 0: l.feeCredit.del p.authors[0] else: l.feeCredit[p.authors[0]] = left
  # split the fee: (100 - reviewerShare)% to cited authors,
  #                reviewerShare% to the reviewers
  let citedPortion = p.fee * (100 - reviewerShare) div 100
  let reviewPortion = p.fee - citedPortion + reg.extraFee
  let edges = l.edgesOf(p)
  if edges.len == 0 and citedPortion > 0:
    # nothing on the DAG to pay (an inaugural paper citing only references
    # not yet imported): the cited share goes to the common pool
    l.balances[commonPoolId] = l.balances.getOrDefault(commonPoolId, 0) + citedPortion
  if edges.len > 0 and citedPortion > 0:
    # each cited paper's share is split between its authors (authorShares:
    # half to first and last, half to the rest); an imported work's author
    # is paid through their ORCID iD (held until it declares a key), or into
    # the common pool without one; a self-citation (an author of this paper
    # cited) pays the treasury, not the author
    let perPaper = apportion(citedPortion, newSeq[int](edges.len).mapIt(1))
    for e, pid in edges:
      let share = perPaper[e]
      let cited = l.papers[pid]
      if l.edges.anyIt(it.target == pid and it.kind == skRetracts):
        # a retracted paper earns nothing more: its share goes to the treasury
        l.balances[treasuryId] = l.balances.getOrDefault(treasuryId, 0) + share
        continue
      let shares = authorShares(cited.authors.len, share)
      var paid = 0
      for x in shares: paid += x
      if share - paid > 0:
        l.balances[commonPoolId] = l.balances.getOrDefault(commonPoolId, 0) + share - paid
      for i, a in cited.authors:
        let each = shares[i]
        if not cited.imported:
          let dest = if l.isSelfCitation(p, a, ""): commonPoolId else: a
          l.balances[dest] = l.balances.getOrDefault(dest, 0) + each
          continue
        let orcid = if i < cited.authorOrcids.len: cited.authorOrcids[i] else: ""
        var key = ""
        for k in l.keysOf(orcid):
          if not l.isRevoked(k): key = k
        if orcid.len == 0 or l.isSelfCitation(p, key, orcid):
          l.balances[commonPoolId] = l.balances.getOrDefault(commonPoolId, 0) + each
        elif key.len > 0:
          l.balances[key] = l.balances.getOrDefault(key, 0) + each
        else:
          l.held[orcid] = l.held.getOrDefault(orcid, 0) + each
  # pay every completed review, whatever the verdict, of this version and
  # of the earlier ones a revision answered: one share per reviewer, 20%
  # more for one who reproduced the results. Paid only now, when the
  # process has ended: an anonymous reviewer's share is held under their
  # pseudonym until, the paper published, they claim it (claimReview),
  # which also reveals who they were.
  var reviewers: seq[string]
  var weights: seq[int]
  for r in reg.previous & reg.reviews:
    if r.verdict == rvAbstain: continue
    let w = if r.reproduced == "yes": 12 else: 10
    let k = reviewers.find(r.reviewerId)
    if k < 0:
      reviewers.add r.reviewerId
      weights.add w
    else:
      weights[k] = max(weights[k], w)
  if reviewers.len > 0 and reviewPortion > 0:
    var paid = 0
    let shares = apportion(reviewPortion, weights)
    for i, r in reviewers:
      let share = shares[i]
      paid += share
      if r.startsWith("link:"):
        let key = p.id & "|" & r
        l.heldReviews[key] = l.heldReviews.getOrDefault(key, 0) + share
      else:
        l.balances[r] = l.balances.getOrDefault(r, 0) + share
    if reviewPortion - paid > 0:
      l.balances[commonPoolId] = l.balances.getOrDefault(commonPoolId, 0) + reviewPortion - paid
  l.seeds[p.id] = reg.seed
  l.committedAt[p.id] = l.now
  var accepted: seq[string]
  for r in reg.reviews:
    if r.verdict == rvAccept and r.reviewerId notin accepted: accepted.add r.reviewerId
  l.acceptedBy[p.id] = accepted
  l.papers[p.id] = p
  l.order.add p.id
  for i in 0 ..< l.pending.len:
    if l.pending[i].paper.id == p.id:
      l.pending.delete i
      break
  reg.reviews.setLen 0
  # the pool just grew: papers waiting for one may now be drawn, and draws
  # short of their seats take the next reviewers
  if l.byRule:
    for i in 0 ..< l.pending.len:
      if l.pending[i].candidates.len == 0:
        discard l.drawCandidates(l.pending[i])
      else:
        discard l.topUp(l.pending[i])

# -- genesis -------------------------------------------------------------------
proc newLedger*(initialSupply = 0; identities: seq[string] = @[];
                funders: seq[string] = @[]; funderAllocation = 0;
                funderQuorum = 0): Ledger =
  ## A fresh ledger; a genesis supply of `initialSupply` whole coins is split
  ## evenly among the founding identities (their starting stake against
  ## sybil reviewers). The DAG funder's keys (`funders`) control the
  ## treasury together: a spend needs `funderQuorum` of them (default: a
  ## majority). The treasury receives `funderAllocation` whole coins at
  ## genesis, on top of that supply. Balances are kept in micro-coins.
  result.supply = (initialSupply + funderAllocation) * coinUnit
  result.funders = funders
  result.councilSeats = defaultCouncilSeats
  result.councilQuorum = defaultCouncilQuorum
  result.councilYears = defaultCouncilYears
  result.councilFrom = defaultCouncilFrom
  result.funderQuorum =
    if funderQuorum > 0: min(funderQuorum, max(1, funders.len))
    else: funders.len div 2 + 1
  if funderAllocation > 0:
    result.balances[treasuryId] = funderAllocation * coinUnit
  result.founders = identities
  result.drawSize = defaultDrawSize
  result.drawMin = defaultDrawMin
  result.reviewDays = defaultReviewDays
  result.fieldMin = defaultFieldMin
  if identities.len > 0 and initialSupply > 0:
    let shares = apportion(initialSupply * coinUnit, newSeq[int](identities.len).mapIt(1))
    for i, id in identities:
      result.balances[id] = shares[i]

proc importPaper*(l: var Ledger; doi: string; title: string;
                  authors: seq[string]; orcids: seq[string] = @[]) =
  ## Import a traditional paper into the DAG by DOI. Creates a committed
  ## node with no citations (it predates the DAG), marked imported: it is
  ## an edge for the papers citing it, but not a reviewed paper. The DOI
  ## is part of its id (two works with one title stay apart). `orcids`,
  ## parallel to `authors`, is where their share of citing fees is held.
  ## The DOI -> ID mapping goes into the genesis registry.
  let key = doi.toLowerAscii
  var p = makePaper(title, authors, @[], fee = 0, content = "doi:" & key)
  p.imported = true
  p.authorOrcids = orcids
  l.papers[p.id] = p
  l.order.add p.id
  l.genesisDoi[key] = p.id

proc suggestReviewers*(l: Ledger; p: Paper): seq[tuple[id: string, score: int]] =
  ## Rank potential reviewers by citation-graph proximity:
  ##   +3 for each direct citation (author of a paper this paper cites)
  ##   +1 for each co-citation (author of a paper citing the same refs)
  ## Excludes the paper's own authors. Higher score = closer to the field.
  var scores: Table[string, int]
  for c in p.citations:
    if l.papers.hasKey(c.paperId):
      let cited = l.papers[c.paperId]
      for a in cited.authors:
        if a notin p.authors:
          scores[a] = scores.getOrDefault(a, 0) + 3   # direct expertise
  # co-citation: authors of papers citing the same references
  for c in p.citations:
    for pid, other in l.papers:
      if pid != p.id and other.citations.anyIt(it.paperId == c.paperId):
        for a in other.authors:
          if a notin p.authors:
            scores[a] = scores.getOrDefault(a, 0) + 1   # co-citation
  # rank by score (descending): simple insertion into the right slot
  for id, score in scores:
    var inserted = false
    for i in 0 ..< result.len:
      if score > result[i].score:
        result.insert (id, score), i
        inserted = true
        break
    if not inserted:
      result.add (id, score)

proc blindCopy*(text: string): string =
  ## Strip identifying sections for blind review: author, email, funding,
  ## acknowledgments, CRedit. The reviewer sees the science, not the lab.
  var lines: seq[string]
  var skipping = false
  for ln in text.splitLines():
    let low = ln.toLowerAscii()
    # stop skipping when we hit the next top-level heading
    if skipping and ln.startsWith("*") and not ln.startsWith("* "):
      skipping = false
    if skipping and ln.startsWith("* "):
      skipping = false
    # skip identifying headers
    if low.startsWith("#+author:") or low.startsWith("#+email:"):
      continue
    # skip funding/acknowledgment/credit sections
    if ln.startsWith("* ") and (
       low.contains("funding") or low.contains("acknowledg") or
       low.contains("credit") or low.contains("acknowledgement")):
      skipping = true
      continue
    if skipping:
      continue
    lines.add ln
  lines.join("\n")

proc faucetText*(toId: string): string = "wkb-dag faucet\nkey " & toId

proc faucet*(l: var Ledger; toId: string; signature = "") =
  ## Give a small amount to a new identity so a new author can pay a first
  ## fee. On a signed ledger: only to a declared, unrevoked key, claimed by
  ## that key (`signature` over faucetText), and once per ORCID iD -- more
  ## keys for one ORCID iD get nothing. The archive taking the record also
  ## checks the key is on that ORCID record, so invented or borrowed ORCID
  ## iDs get nothing (the ledger replays without network, so that check is
  ## the archive's). On an unsigned (test) ledger: once per name.
  if l.balances.hasKey(toId):
    raise newException(LedgerError, "identity already exists: " & toId)
  if l.requireSignatures:
    if not l.declarations.hasKey(toId):
      raise newException(LedgerError, "the faucet is for declared keys")
    if l.isRevoked(toId):
      raise newException(LedgerError, "the faucet is not for revoked keys")
    if not verify(toId, faucetText(toId), signature):
      raise newException(LedgerError, "a faucet claim must be signed by the key itself")
    let orcid = l.declarations[toId].orcid
    if orcid in l.faucetOrcids:
      raise newException(LedgerError, "the faucet already paid this ORCID iD")
    l.faucetOrcids.add orcid
  l.balances[toId] = faucetAmount
  l.feeCredit[toId] = faucetAmount             # for its own fees, not to transfer
  l.supply += faucetAmount                     # minted: the supply says so

proc transferText*(fromId, toId: string; amount, seq: int): string =
  "wkb-dag transfer\nfrom " & fromId & "\nto " & toId & "\namount " & $amount &
    "\nseq " & $seq

proc signTransfer*(id: Identity; fromId, toId: string; amount, seq: int): string =
  ## Sign a transfer; `fromId` is our key, or the treasury when we are the
  ## funder. `seq` is the account's next number (transferSeq + 1).
  id.sign(transferText(fromId, toId, amount, seq))

proc transfer*(l: var Ledger; fromId, toId: string; amount: int) =
  ## An existing member invites a new author by transferring coins.
  ## This is the onboarding mechanism: you need coins to register a
  ## paper, and you get coins by being cited or by invitation.
  if amount <= 0: raise newException(LedgerError, "amount must be positive")
  let spendable = l.available(fromId) - l.feeCredit.getOrDefault(fromId)
  if spendable < amount:
    raise newException(LedgerError, "insufficient balance: " &
      formatCoins(max(0, spendable)) & " transferable (fees of papers under " &
      "review are reserved; faucet coins pay only one's own fees), " &
      formatCoins(amount) & " asked")
  l.balances[fromId] = l.balances.getOrDefault(fromId, 0) - amount
  l.balances[toId] = l.balances.getOrDefault(toId, 0) + amount

# -- status edges: retraction, new version, correction, concern -------------

# -- the treasury council: the most cited authors, once the network is mature ------
# The treasury must outlive its funder. While the DAG is young its funders
# sign for it; once enough papers have been reviewed, a council does: the
# `councilSeats` most cited authors of the last `councilYears` years among
# those who stood for the term, a spend needing `councilQuorum` of them.
# Terms are years from genesis; a term's council is fixed at its start from
# the ledger as it was then (papers accepted, and stands posted, before it),
# so the signer set never changes while a spend is being signed.

proc termOf*(l: Ledger; t: int64): int =
  if l.genesisAt == 0 or t < l.genesisAt: 0 else: int((t - l.genesisAt) div yearSeconds)

proc termStart*(l: Ledger; term: int): int64 = l.genesisAt + int64(term) * yearSeconds

proc standText*(key: string; term: int): string =
  "wkb-dag stand\nkey " & key & "\nterm " & $term

proc stand*(l: var Ledger; key: string; term: int; signature: string) =
  ## A key offers to serve on the treasury council for `term` (a coming
  ## term: stands for the current one would change a fixed council).
  if term <= l.termOf(l.now):
    raise newException(LedgerError, "one stands for a coming term (the current is " &
                       $l.termOf(l.now) & ")")
  if not l.declarations.hasKey(key) or l.isRevoked(key):
    raise newException(LedgerError, "only a declared key can stand")
  if not verify(key, standText(key, term), signature):
    raise newException(LedgerError, "stand signature does not verify")
  var list = l.stands.getOrDefault(term)
  if key notin list: list.add key
  l.stands[term] = list

proc citationCounts*(l: Ledger; fromT, toT: int64): Table[string, int] =
  ## Citations received in [fromT, toT): each paper accepted then cites
  ## reviewed papers; every author of a cited paper scores one, unless they
  ## also wrote the citing paper, under any key of theirs (self-citations
  ## do not count).
  for pid, at in l.committedAt:
    if at < fromT or at >= toT: continue
    let citing = l.papers[pid]
    for e in l.edgesOf(citing):
      let cited = l.papers[e]
      if cited.imported: continue
      for a in cited.authors:
        if not l.isSelfCitation(citing, a, ""):
          result[a] = result.getOrDefault(a) + 1

proc councilFor*(l: Ledger; term: int): seq[string] =
  ## The council of `term`: of those who stood for it (declared, unrevoked),
  ## the most cited over the window before the term began; ties by key.
  let start = l.termStart(term)
  let counts = l.citationCounts(start - int64(l.councilYears) * yearSeconds, start)
  var ranked: seq[(int, string)]
  for k in l.stands.getOrDefault(term):
    if l.isRevoked(k): continue
    let c = counts.getOrDefault(k)
    if c > 0: ranked.add (-c, k)
  ranked.sort()
  for (_, k) in ranked[0 ..< min(ranked.len, l.councilSeats)]: result.add k

proc reviewedBefore(l: Ledger; t: int64): int =
  for pid, at in l.committedAt:
    if at < t and not l.papers[pid].imported: inc result

proc treasurySigners*(l: Ledger): tuple[keys: seq[string]; quorum: int; council: bool] =
  ## Who may sign for the treasury now: the council of the current term once
  ## the network is mature (and the council can reach its quorum), else the
  ## funders.
  let term = l.termOf(l.now)
  if l.genesisAt > 0 and l.reviewedBefore(l.termStart(term)) >= l.councilFrom:
    let c = l.councilFor(term)
    if c.len >= l.councilQuorum and l.councilQuorum > 0:
      return (c, l.councilQuorum, true)
  (l.funders, max(1, l.funderQuorum), false)

proc signedTransfer*(l: var Ledger; fromId, toId: string; amount, seq: int;
                     signatures: openArray[(string, string)]) =
  ## A transfer as a ledger record, numbered so it cannot be replayed (`seq`
  ## must be the account's next number). From an account: signed by its own
  ## key. From the treasury: signed by at least `funderQuorum` distinct
  ## funder keys, each over the same transfer. This is how the treasury
  ## sells coins: payment off the ledger, a signed transfer on it.
  ## `signatures`: (signer key, signature) pairs.
  if seq != l.transferSeq.getOrDefault(fromId) + 1:
    raise newException(LedgerError, "transfer number " & $seq & " is not the next (" &
                       $(l.transferSeq.getOrDefault(fromId) + 1) & ")")
  let text = transferText(fromId, toId, amount, seq)
  let (signers, quorum, council) = l.treasurySigners()
  var valid: seq[string]
  for (signer, signature) in signatures:
    let allowed = if fromId == treasuryId: signer in signers else: signer == fromId
    if allowed and signer notin valid and not l.isRevoked(signer) and
       verify(signer, text, signature):
      valid.add signer
  let needed = if fromId == treasuryId: quorum else: 1
  if fromId == treasuryId and signers.len == 0:
    raise newException(LedgerError, "this ledger has no DAG funder to spend the treasury")
  if valid.len < needed:
    raise newException(LedgerError,
      (if fromId == treasuryId:
         "the treasury needs " & $needed & " of the " &
         (if council: "council's " else: "funders' ") & $signers.len &
         " signatures, " & $valid.len & " valid"
       else: "a transfer must be signed by the account's own key"))
  l.transfer(fromId, toId, amount)
  l.transferSeq[fromId] = seq

proc quorum(l: Ledger; target: Paper; issuers: seq[string]; needed = minReviewers): bool =
  ## At least `needed` distinct staked identities, none an author.
  var seen: seq[string]
  for i in issuers:
    if i notin seen and i notin target.authors and l.hasStake(i):
      seen.add i
  seen.len >= needed

proc hitTrust(l: var Ledger; target: PaperId) =
  ## A paper retracted by others: a trust hit for each of its authors (every
  ## key declared for an author listed by ORCID iD) and for each reviewer
  ## who accepted it and whose key is known (an anonymous reviewer, once
  ## they claimed their pay).
  let p = l.papers[target]
  var authors, reviewers: seq[string]
  for a in p.authors:
    for k in (if a.isKeyId: @[a] else: l.keysOf(a)):
      if k notin authors: authors.add k
  for r in l.acceptedBy.getOrDefault(target):
    let k = if r.startsWith("link:"): l.revealed.getOrDefault(target & "|" & r) else: r
    if k.len > 0 and k notin reviewers and k notin authors: reviewers.add k
  for k in authors: l.endorsements.add Endorsement(endorsed: k, hit: 1)
  for k in reviewers: l.endorsements.add Endorsement(endorsed: k, hit: 2)

proc allAuthors(target: Paper; issuers: seq[string]): bool =
  issuers.len > 0 and issuers.allIt(it in target.authors)

proc addStatusEdge*(l: var Ledger; e: StatusEdge) =
  ## Record a status edge after checking who may issue it:
  ##   retracts    -- the paper's authors, or a quorum of staked non-authors
  ##   supersedes  -- the paper's authors; the replacement must be committed
  ##                  and share an author
  ##   corrects    -- the paper's authors
  ##   concern     -- a quorum of staked non-authors
  ##   resolves    -- a quorum of staked non-authors; needs an open concern
  if not l.papers.hasKey(e.target):
    raise newException(LedgerError, "status edge on an unregistered paper: " & e.target)
  if e.issuers.len == 0:
    raise newException(LedgerError, "status edge without issuers")
  let target = l.papers[e.target]
  let byAuthors = allAuthors(target, e.issuers)
  let ok = case e.kind
    of skRetracts:
      byAuthors or (l.quorum(target, e.issuers, retractVoters) and
                    l.concernSince.hasKey(e.target) and
                    l.now >= l.concernSince[e.target] + concernDays * daySeconds)
    of skSupersedes, skCorrects: byAuthors
    of skConcern, skResolves: l.quorum(target, e.issuers)
  if not ok:
    raise newException(LedgerError, "not allowed to issue '" & $e.kind &
      "' on " & e.target[0 ..< min(8, e.target.len)] &
      (if e.kind == skRetracts and not byAuthors:
         " (by others: " & $retractVoters & " staked non-authors, on a paper under concern for " &
         $concernDays & " days)" else: ""))
  if e.kind == skRetracts and l.edges.anyIt(it.target == e.target and it.kind == skRetracts):
    raise newException(LedgerError, "already retracted")
  if e.kind == skSupersedes:
    if not l.papers.hasKey(e.replacement):
      raise newException(LedgerError, "replacement is not committed: " & e.replacement)
    if not l.papers[e.replacement].authors.anyIt(it in target.authors):
      raise newException(LedgerError, "replacement shares no author with the paper")
  if e.kind == skResolves:
    var open = 0
    for x in l.edges:
      if x.target == e.target:
        if x.kind == skConcern: inc open
        elif x.kind == skResolves: open = 0
    if open == 0:
      raise newException(LedgerError, "no open concern to resolve")
  l.edges.add e
  case e.kind
  of skConcern:
    if not l.concernSince.hasKey(e.target): l.concernSince[e.target] = l.now
  of skResolves: l.concernSince.del e.target
  of skRetracts:
    l.concernSince.del e.target
    if not byAuthors: l.hitTrust(e.target)      # misconduct: authors and reviewers
  else: discard

proc statusEdges*(l: Ledger; id: PaperId): seq[StatusEdge] =
  ## The edges on one paper, in issue order.
  for e in l.edges:
    if e.target == id: result.add e

proc status*(l: Ledger; id: PaperId): PaperStatus =
  ## The paper's current status. Precedence: retracted > under concern >
  ## superseded > corrected > current. A later `resolves` lifts concerns.
  var retracted, superseded, corrected, concern: bool
  for e in l.statusEdges(id):
    case e.kind
    of skRetracts: retracted = true
    of skSupersedes: superseded = true
    of skCorrects: corrected = true
    of skConcern: concern = true
    of skResolves: concern = false
  if retracted: psRetracted
  elif concern: psUnderConcern
  elif superseded: psSuperseded
  elif corrected: psCorrected
  else: psCurrent

proc replacementOf*(l: Ledger; id: PaperId): PaperId =
  ## The version that supersedes a paper, or "".
  for e in l.statusEdges(id):
    if e.kind == skSupersedes: result = e.replacement

proc citationWarnings*(l: Ledger; p: Paper): seq[string] =
  ## A line for each paper `p` cites that is not current: retracted, under
  ## an expression of concern, superseded (naming the new version), or
  ## corrected. Shown to the authors before sign-off and to the reviewers.
  for id in l.edgesOf(p):
    let st = l.status(id)
    if st == psCurrent: continue
    let title = if l.papers.hasKey(id): l.papers[id].title else: id[0 ..< 8]
    var line = "cites a " & $st & " paper: " & title
    if st == psSuperseded:
      let r = l.replacementOf(id)
      if r.len > 0 and l.papers.hasKey(r): line.add " (now: " & l.papers[r].title & ")"
    result.add line

proc retract*(l: var Ledger; retractedId: PaperId; issuers: seq[string];
              reason: string): StatusEdge =
  ## Retract a committed paper (a `retracts` edge; the paper stays).
  result = StatusEdge(kind: skRetracts, target: retractedId, issuers: issuers,
                      reason: reason)
  l.addStatusEdge(result)

# -- status by vote: each person signs their own --------------------------------

proc statusVoteText*(v: StatusVote): string =
  "wkb-dag status vote\nkind " & $v.kind & "\npaper " & v.target & "\nreason " & v.reason &
    "\nvoter " & v.voter

proc signStatusVote*(id: Identity; kind: StatusKind; target: PaperId; reason = ""): StatusVote =
  result = StatusVote(kind: kind, target: target, reason: reason, voter: id.keyId)
  result.signature = id.sign(result.statusVoteText)

proc votersOf(l: Ledger; p: Paper; kind: StatusKind; after: int64; authors: bool): seq[string] =
  ## Who voted `kind` on `p` from `after` on: its authors, or the others.
  for v in l.statusVotes:
    if v.target != p.id or v.kind != kind or v.at < after: continue
    if (v.voter in p.authors) == authors and v.voter notin result: result.add v.voter

proc settleStatus*(l: var Ledger; target: PaperId): string =
  ## Turn the votes on `target` into what they decide, when they are enough:
  ## a concern (`minReviewers` staked non-authors), its resolution (as many,
  ## voting after it opened), a retraction by its authors (every author with
  ## a key), or by others (`retractVoters` staked non-authors voting after
  ## the concern opened, once it has been open `concernDays`). Returns what
  ## happened ("" nothing).
  if not l.papers.hasKey(target): return ""
  let p = l.papers[target]
  if l.edges.anyIt(it.target == target and it.kind == skRetracts): return ""
  let since = l.concernSince.getOrDefault(target, -1)
  var lastResolve = -1'i64                    # votes before a resolution are spent
  for v in l.statusVotes:
    if v.target == target and v.kind == skResolves and since < 0: lastResolve = max(lastResolve, v.at)
  # by its authors: all of those who hold a key
  let keyed = p.authors.filterIt(it.isKeyId)
  let mine = l.votersOf(p, skRetracts, 0, authors = true)
  if keyed.len > 0 and keyed.allIt(it in mine):
    l.addStatusEdge(StatusEdge(kind: skRetracts, target: target, issuers: keyed,
                               reason: "retracted by its authors"))
    return "retracted by its authors"
  if since < 0:
    let c = l.votersOf(p, skConcern, lastResolve + 1, authors = false)
    if l.quorum(p, c):
      l.addStatusEdge(StatusEdge(kind: skConcern, target: target, issuers: c))
      return "under concern"
    return ""
  let fix = l.votersOf(p, skResolves, since, authors = false)
  if l.quorum(p, fix):
    l.addStatusEdge(StatusEdge(kind: skResolves, target: target, issuers: fix))
    return "concern resolved"
  let others = l.votersOf(p, skRetracts, since, authors = false)
  if l.quorum(p, others, retractVoters) and l.now >= since + concernDays * daySeconds:
    l.addStatusEdge(StatusEdge(kind: skRetracts, target: target, issuers: others,
                               reason: "retracted by " & $others.len & " reviewers after a concern"))
    return "retracted by others"
  ""

proc recordStatusVote*(l: var Ledger; v: StatusVote): string =
  ## Record a vote (signed by a declared, unrevoked key, on a committed
  ## paper; once per voter, kind and concern) and settle what it decides.
  var v = v
  if not l.papers.hasKey(v.target): raise newException(LedgerError, "not a paper on the DAG: " & v.target)
  if v.kind notin {skConcern, skResolves, skRetracts}:
    raise newException(LedgerError, "votes are for concern, resolves or retracts")
  if not verify(v.voter, v.statusVoteText, v.signature):
    raise newException(LedgerError, "status vote signature does not verify")
  if l.isRevoked(v.voter): raise newException(LedgerError, "vote by a revoked key")
  if l.requireSignatures and not l.declarations.hasKey(v.voter):
    raise newException(LedgerError, "the voter's key is not declared")
  let p = l.papers[v.target]
  let author = v.voter in p.authors
  if v.kind != skRetracts and author:
    raise newException(LedgerError, "an author cannot vote a concern on their own paper")
  if not author and not l.hasStake(v.voter):
    raise newException(LedgerError, "only reviewers (founders and authors of accepted papers) vote")
  if l.edges.anyIt(it.target == v.target and it.kind == skRetracts):
    raise newException(LedgerError, "already retracted")
  if v.kind == skRetracts and not author and not l.concernSince.hasKey(v.target):
    raise newException(LedgerError, "others vote to retract only a paper under concern")
  v.at = l.now
  l.statusVotes.add v
  l.settleStatus(v.target)

proc concernAnswerText*(a: ConcernAnswer): string =
  "wkb-dag concern answer\npaper " & a.paperId & "\ndocument " & a.address & "\nsigner " & a.signer

proc signConcernAnswer*(id: Identity; paperId: PaperId; address: string): ConcernAnswer =
  result = ConcernAnswer(paperId: paperId, address: address, signer: id.keyId)
  result.signature = id.sign(result.concernAnswerText)

proc recordConcernAnswer*(l: var Ledger; a: ConcernAnswer) =
  ## An author answers the concern their paper is under (signed by their
  ## declared, unrevoked key; the document on the archives by its address).
  var a = a
  if not l.papers.hasKey(a.paperId): raise newException(LedgerError, "not a paper on the DAG: " & a.paperId)
  if not l.concernSince.hasKey(a.paperId):
    raise newException(LedgerError, "the paper is not under concern")
  if a.signer notin l.papers[a.paperId].authors:
    raise newException(LedgerError, "only its authors answer a concern")
  if not verify(a.signer, a.concernAnswerText, a.signature):
    raise newException(LedgerError, "answer signature does not verify")
  if l.isRevoked(a.signer): raise newException(LedgerError, "answer by a revoked key")
  if l.requireSignatures and not l.declarations.hasKey(a.signer):
    raise newException(LedgerError, "the author's key is not declared")
  if a.address.len != 64 or not a.address.allCharsInSet(HexDigits):
    raise newException(LedgerError, "the answer is not a stored document")
  a.at = l.now
  l.answers.mgetOrPut(a.paperId, @[]).add a

proc concernOf*(l: Ledger; id: PaperId): tuple[until: int64; reasons: seq[string];
                                              answers: seq[ConcernAnswer]] =
  ## The open concern on a paper: when others may retract it (0: no concern),
  ## the reasons its voters gave, and the authors' answers since it opened.
  let since = l.concernSince.getOrDefault(id, -1)
  if since < 0: return
  result.until = since + concernDays * daySeconds
  for v in l.statusVotes:
    if v.target == id and v.kind == skConcern and v.reason.len > 0 and v.reason notin result.reasons:
      result.reasons.add v.reason
  for a in l.answers.getOrDefault(id):
    if a.at >= since: result.answers.add a

proc settleDue*(l: var Ledger): seq[PaperId] =
  ## Retractions whose waiting time has passed (no record of their own).
  for target in l.concernSince.keys.toSeq:
    if l.settleStatus(target).len > 0: result.add target

# -- BibTeX integration: the citation graph extracts itself --------------------
proc citationsFromBib*(l: Ledger; bib: BibFile): seq[Citation] =
  ## Walk a .bib file and build citation edges. For each entry:
  ##   - If it has a `dagid`, cite that DAG paper directly.
  ##   - If it has a `doi` but no `dagid`, look up the genesis registry.
  ##   - If neither, it's a dangling edge (cites outside the DAG) -- skip.
  for e in bib:
    let dagid = e.bibDagId()
    if dagid.len > 0:
      if l.isCommitted(dagid):
        result.add Citation(paperId: dagid, doi: e.bibDoi())
    else:
      let doi = e.bibDoi()
      if doi.len > 0 and l.genesisDoi.hasKey(doi.toLowerAscii):
        result.add Citation(paperId: l.genesisDoi[doi.toLowerAscii], doi: doi)

proc submitFromBib*(l: var Ledger; title: string; authors: seq[string];
                    bib: BibFile; fee = defaultFee): Paper =
  ## Submit a paper whose citations are auto-extracted from its .bib file.
  ## This is the main entry point: authors write LaTeX, include a .bib
  ## with `dagid` fields, and the DAG builds the citation edges.
  let citations = l.citationsFromBib(bib)
  if citations.len == 0:
    raise newException(LedgerError,
      "no DAG-citable references found in the .bib file")
  result = makePaper(title, authors, citations, fee)
  l.submit(result)

proc bibEntryFor*(l: Ledger; p: Paper): BibEntry =
  ## Generate the BibTeX entry for a committed paper, including its
  ## `dagid` -- so others can cite it and the citation graph grows.
  result = BibEntry(typ: "article", key: p.id[0 ..< 8])
  result.fields["title"] = p.title
  result.fields["author"] = p.authors.join(" and ")
  result.fields["dagid"] = p.id
  if p.citations.len > 0:
    result.fields["doi"] = p.citations[0].doi

proc retractionFromBib*(l: var Ledger; bib: BibFile;
                        issuers: seq[string]): StatusEdge =
  ## Detect a retraction entry in a .bib file (has a `retracts` field)
  ## and record the `retracts` edge. The entry's title (or DOI) is the
  ## reason.
  for e in bib:
    let retracts = e.bibRetracts()
    if retracts.len > 0 and l.isCommitted(retracts):
      let reason = e.fields.getOrDefault("title", e.bibDoi())
      return l.retract(retracts, issuers, reason)
  raise newException(LedgerError, "no valid retraction entry in .bib file")
