## The citation-graph DAG ledger: BibTeX integration, SHA-1 IDs,
## genesis registry, retraction, and the full lifecycle.
##   nim c -r --hints:off src/test_dag.nim

import std/[strutils, tables, sequtils]
import wkbdag, wkbrecords
import wkbbib

var fails = 0
template check(name: string; cond: bool) =
  if cond: echo "ok   ", name
  else: echo "FAIL ", name; inc fails

# -- BibTeX parser --------------------------------------------------------------
block:
  let bib = parseBib("""
@article{smith2024,
  title = {A Great Paper},
  author = {Smith, John and Doe, Jane},
  year = {2024},
  doi = {10.1234/smith2024},
  dagid = {a3f5b8c9d2e1f4a5b6c7d8e9f0a1b2c3d4e5f6a7b},
}

@inproceedings{jones2023,
  title = {Another Paper},
  author = {Jones, Bob},
  year = {2023},
  doi = {10.5678/jones2023},
}

@comment{this is a comment and should be skipped}

@string{venue = {Journal of Great Things}}

@article{brown2025,
  title = {A Third Paper},
  author = {Brown, Carol},
  year = {2025},
  dagid = {f6a7b8c9d0e1f2a3b4c5d6e7f8a9b0c1d2e3f4a5b},
  retracts = {a3f5b8c9d2e1f4a5b6c7d8e9f0a1b2c3d4e5f6a7b},
}
""")
  check "parsed 3 entries", bib.len == 3
  check "comment skipped", not bib.anyIt(it.key == "this")

  let e1 = bib[0]
  check "entry type", e1.typ == "article"
  check "entry key", e1.key == "smith2024"
  check "title field", e1.bibTitle() == "A Great Paper"
  check "doi field", e1.bibDoi() == "10.1234/smith2024"
  check "dagid field", e1.bibDagId().len >= 40
  check "authors parsed", e1.bibAuthors() == @["Smith, John", "Doe, Jane"]

  let e2 = bib[1]
  check "no dagid", e2.bibDagId() == ""
  check "has doi", e2.bibDoi() == "10.5678/jones2023"

  let e3 = bib[2]
  check "retracts field", e3.bibRetracts() == e1.bibDagId()

  # round-trip: render back to BibTeX
  let rendered = e1.toBib()
  check "round-trip contains dagid", "dagid" in rendered
  let reparsed = parseBib(rendered)
  check "round-trip reparses", reparsed.len == 1
  check "round-trip dagid matches", reparsed[0].bibDagId() == e1.bibDagId()

# -- SHA-1 paper IDs ------------------------------------------------------------
block:
  let c1 = @[Citation(paperId: "abc123")]
  let c2 = @[Citation(paperId: "abc123")]
  let id1 = paperHash("Same Title", @["alice"], c1)
  let id2 = paperHash("Same Title", @["alice"], c2)
  check "deterministic hash", id1 == id2
  check "hash is 40 chars (SHA-1)", id1.len == 40
  let id3 = paperHash("Different Title", @["alice"], c1)
  check "different content = different hash", id1 != id3

# -- full lifecycle with BibTeX auto-extraction ----------------------------------
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox", "carol@tox", "dave@tox"])

  # import a traditional paper by DOI (the genesis registry)
  l.importPaper("10.1234/foundational", "The Foundational Paper",
                @["elder@tox"])
  check "imported paper committed", l.papers.len == 1
  check "genesis registry has DOI", l.genesisDoi.hasKey("10.1234/foundational")

  # alice writes a paper citing the foundational paper via its DOI
  # (the .bib entry has a doi but no dagid -- the genesis registry resolves it)
  let bib1 = parseBib("""
@article{foundational,
  title = {The Foundational Paper},
  author = {Elder, Wise},
  year = {1990},
  doi = {10.1234/foundational},
}
""")
  let p1 = l.submitFromBib("Alice's New Results", @["alice@tox"], bib1)
  check "auto-extracted citation from DOI", p1.citations.len == 1
  check "citation resolves to genesis", p1.citations[0].doi == "10.1234/foundational"
  check "submitted", l.pending.len == 1

  # 3 reviewers accept
  for r in ["bob@tox", "carol@tox", "dave@tox"]:
    l.addReview(p1.id, Review(paperId: p1.id, reviewerId: r, verdict: rvAccept))
  var reg = l.pending[0]
  check "ready to commit", l.readyToCommit(reg)

  # commit: alice pays, the foundational paper's author earns
  let aliceBefore = l.balances["alice@tox"]
  let poolBefore = l.balances.getOrDefault(commonPoolId, 0)
  l.commit(reg)
  check "committed", l.isCommitted(p1.id)
  check "alice paid", l.balances["alice@tox"] == aliceBefore - 10 * coinUnit
  # elder, an imported work's author without an ORCID iD: the common pool
  check "imported author without ORCID: share to the pool",
    l.balances.getOrDefault(commonPoolId, 0) == poolBefore + 7 * coinUnit

  # generate the BibTeX entry for alice's paper (with its dagid)
  let bibOut = l.bibEntryFor(p1)
  check "generated entry has dagid", bibOut.bibDagId() == p1.id
  check "generated entry has title", bibOut.bibTitle() == "Alice's New Results"

  # bob cites alice's paper using the generated .bib entry
  let bib2 = parseBib(bibOut.toBib())
  check "bob's bib parses", bib2.len == 1
  check "bob's bib has alice's dagid", bib2[0].bibDagId() == p1.id

  let p2 = l.submitFromBib("Bob Follows Up", @["bob@tox"], bib2)
  check "bob cites alice via dagid", p2.citations.len == 1
  check "citation points to alice's paper", p2.citations[0].paperId == p1.id

  # 3 reviewers accept bob's paper
  for r in ["alice@tox", "carol@tox", "dave@tox"]:
    l.addReview(p2.id, Review(paperId: p2.id, reviewerId: r, verdict: rvAccept))
  reg = l.pending[0]
  let aliceMid = l.balances["alice@tox"]
  l.commit(reg)
  check "alice earned from bob's citation",
    l.balances["alice@tox"] == aliceMid + 8 * coinUnit   # 7 cited + 1 as a reviewer

  # the DAG: foundational <- p1 <- p2 (topological order)
  check "DAG has 3 papers", l.papers.len == 3
  check "topological order", l.order.len == 3

  # retraction via BibTeX
  let retBib = parseBib("""
@article{retraction1,
  title = {RETRACTION: Bob Follows Up},
  author = {Bob},
  year = {2025},
  retracts = {""" & p2.id & """},
}
""")
  let ret = l.retractionFromBib(retBib, @["bob@tox"])
  check "retraction is an edge", ret.kind == skRetracts
  check "retraction targets p2", ret.target == p2.id
  check "p2 now retracted", l.status(p2.id) == psRetracted
  check "p2 still on the DAG", l.isCommitted(p2.id)

  # dangling edges: a .bib entry with no dagid and no genesis DOI is skipped
  let bib3 = parseBib("""
@article{unknown,
  title = {Some Random Paper},
  author = {Nobody},
  year = {2020},
}
""")
  let cites = l.citationsFromBib(bib3)
  check "dangling edge skipped", cites.len == 0

  # mixed: one DAG paper + one unknown
  let bib4 = parseBib("""
@article{known,
  title = {Alice's New Results},
  dagid = {""" & p1.id & """},
}

@article{unknown2,
  title = {Unknown Paper},
  year = {2020},
}
""")
  let mixedCites = l.citationsFromBib(bib4)
  check "mixed: only DAG-citable found", mixedCites.len == 1

# -- reviewer reward: the fee splits between cited authors and reviewers ----
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox", "carol@tox", "dave@tox"])
  l.importPaper("10.1/genesis", "Genesis Paper", @["elder@tox"], @["0000-0002-1825-0097"])
  let p1 = makePaper("Test Paper", @["alice@tox"],
                     @[Citation(paperId: l.genesisDoi["10.1/genesis"],
                                doi: "10.1/genesis")])
  l.submit(p1)
  for r in ["bob@tox", "carol@tox", "dave@tox"]:
    l.addReview(p1.id, Review(paperId: p1.id, reviewerId: r, verdict: rvAccept))
  var reg = l.pending[0]
  let aliceBefore = l.balances["alice@tox"]
  let bobBefore = l.balances["bob@tox"]
  l.commit(reg)
  # fee = 10 coins; citedPortion = 7 (70%), reviewPortion = 3 (30%)
  # elder's 7 is held for elder's ORCID iD until it declares a key
  # bob, carol, dave each get 1 (3 split among 3 reviewers)
  check "alice paid full fee", l.balances["alice@tox"] == aliceBefore - 10 * coinUnit
  check "cited share held for the ORCID iD", l.held.getOrDefault("0000-0002-1825-0097") == 7 * coinUnit
  let elder = newIdentity("0000-0002-1825-0097")
  l.recordDeclaration(elder.declare("2026-11-25"))
  check "held share paid on declaration", l.balances.getOrDefault(elder.keyId) == 7 * coinUnit and
    not l.held.hasKey("0000-0002-1825-0097")
  check "bob earned reviewer reward", l.balances["bob@tox"] == bobBefore + 1 * coinUnit

# -- stake: a faucet balance is not stake (the Sybil hole) ---------------------
block:
  var l = newLedger(1000, @["alice@tox"])
  l.importPaper("10.9/genesis", "G9", @["elder@tox"])
  let p = makePaper("Sybil Target", @["alice@tox"],
                    @[Citation(paperId: l.genesisDoi["10.9/genesis"])])
  l.submit(p)
  var rejected = 0
  for sybil in ["s1@tox", "s2@tox", "s3@tox"]:
    l.faucet(sybil)
    try:
      l.addReview(p.id, Review(paperId: p.id, reviewerId: sybil, verdict: rvAccept))
    except LedgerError:
      inc rejected
  check "three faucet identities cannot review", rejected == 3
  check "an imported work's author has no stake (not reviewed on the DAG)",
    not l.hasStake("elder@tox")

# -- reviewer pay: every completed review, not only acceptances ----------------
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox", "carol@tox", "dave@tox", "erin@tox",
                           "fay@tox", "gus@tox"])
  l.importPaper("10.8/genesis", "G8", @["elder@tox"])
  let p = makePaper("Pay Test", @["alice@tox"],
                    @[Citation(paperId: l.genesisDoi["10.8/genesis"])])
  l.submit(p)
  l.addReview(p.id, Review(paperId: p.id, reviewerId: "erin@tox", verdict: rvReject))
  for r in ["bob@tox", "carol@tox", "dave@tox", "fay@tox", "gus@tox"]:   # 5 outweigh it
    l.addReview(p.id, Review(paperId: p.id, reviewerId: r, verdict: rvAccept))
  let erinBefore = l.balances["erin@tox"]
  var reg = l.pending[0]
  l.commit(reg)
  check "rejecting reviewer is paid too", l.balances["erin@tox"] > erinBefore

# -- status edges: who may issue what ------------------------------------------
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox", "carol@tox", "dave@tox"])
  l.importPaper("10.7/genesis", "G7", @["elder@tox"])
  let g = l.genesisDoi["10.7/genesis"]
  proc commitPaper(l: var Ledger; title: string; authors: seq[string];
                   cites: seq[PaperId]): Paper =
    result = makePaper(title, authors, cites.mapIt(Citation(paperId: it)))
    l.submit(result)
    for r in ["alice@tox", "bob@tox", "carol@tox", "dave@tox"]:
      if r notin authors:
        l.addReview(result.id, Review(paperId: result.id, reviewerId: r, verdict: rvAccept))
    var reg = l.pending[^1]
    l.commit(reg)
  let v1 = l.commitPaper("Result v1", @["alice@tox"], @[g])
  check "fresh paper is current", l.status(v1.id) == psCurrent

  try:
    l.addStatusEdge(StatusEdge(kind: skCorrects, target: v1.id, issuers: @["bob@tox"]))
    check "non-author cannot correct", false
  except LedgerError:
    check "non-author cannot correct", true
  l.addStatusEdge(StatusEdge(kind: skCorrects, target: v1.id, issuers: @["alice@tox"],
                             reason: "typo in table 2"))
  check "author corrects", l.status(v1.id) == psCorrected

  try:
    l.addStatusEdge(StatusEdge(kind: skConcern, target: v1.id, issuers: @["bob@tox"]))
    check "one person cannot raise a concern", false
  except LedgerError:
    check "one person cannot raise a concern", true
  l.addStatusEdge(StatusEdge(kind: skConcern, target: v1.id,
                             issuers: @["bob@tox", "carol@tox", "dave@tox"]))
  check "quorum raises a concern", l.status(v1.id) == psUnderConcern
  l.addStatusEdge(StatusEdge(kind: skResolves, target: v1.id,
                             issuers: @["bob@tox", "carol@tox", "dave@tox"]))
  check "quorum resolves it", l.status(v1.id) == psCorrected

  let v2 = l.commitPaper("Result v2", @["alice@tox"], @[g, v1.id])
  l.addStatusEdge(StatusEdge(kind: skSupersedes, target: v1.id,
                             issuers: @["alice@tox"], replacement: v2.id))
  check "superseded by v2", l.status(v1.id) == psSuperseded
  try:
    l.addStatusEdge(StatusEdge(kind: skRetracts, target: v2.id, issuers: @["bob@tox"]))
    check "one non-author cannot retract", false
  except LedgerError:
    check "one non-author cannot retract", true
  var three = false
  try: discard l.retract(v2.id, @["bob@tox", "carol@tox", "dave@tox"], "misconduct")
  except LedgerError: three = true
  check "three non-authors no longer retract (five, after a concern: test_status)", three
  discard l.retract(v2.id, @["alice@tox"], "an error in the analysis")
  check "its author retracts it", l.status(v2.id) == psRetracted

# -- faucet: new author bootstrap ----------------------------------------------
block:
  var l = newLedger(1000, @["alice@tox"])
  l.faucet("newbie@tox")
  check "faucet gives coins", l.balances["newbie@tox"] == faucetAmount
  try:
    l.faucet("newbie@tox")
    check "faucet is once-only", false
  except LedgerError:
    check "faucet is once-only", true

# -- anti-gaming: reviewer must have stake --------------------------------------
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox"])
  l.importPaper("10.2/genesis", "G2", @["system"])
  let p = makePaper("Stake Test", @["alice@tox"],
                    @[Citation(paperId: l.genesisDoi["10.2/genesis"])])
  l.submit(p)
  # nobody@tox has no coins and no papers -- no stake
  try:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: "nobody@tox", verdict: rvAccept))
    check "no-stake reviewer rejected", false
  except LedgerError:
    check "no-stake reviewer rejected", true
  # alice is the author -- can't review her own paper
  try:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: "alice@tox", verdict: rvAccept))
    check "self-review rejected", false
  except LedgerError:
    check "self-review rejected", true
  # bob has coins (genesis) -- has stake
  l.addReview(p.id, Review(paperId: p.id, reviewerId: "bob@tox", verdict: rvAccept))
  check "staked reviewer accepted", true

# -- blind copy: strips identifying sections ------------------------------------
block:
  let paper = """#+TITLE: A Great Paper
#+AUTHOR: Alice Smith, Bob Jones
#+EMAIL: alice@university.edu

* Introduction
We study the thing.

* Methods
We used the method.

* Funding
This work was funded by Grant #12345.

* Acknowledgments
Thanks to the lab.

* CRedit
Alice: Conceptualization. Bob: Writing.
"""
  let blind = blindCopy(paper)
  check "blind strips author", not blind.contains("Alice Smith")
  check "blind strips email", not blind.contains("alice@university.edu")
  check "blind strips funding", not blind.contains("Grant #12345")
  check "blind strips acknowledgments", not blind.contains("Thanks to the lab")
  check "blind strips credit", not blind.contains("Conceptualization")
  check "blind keeps title", blind.contains("A Great Paper")
  check "blind keeps methods", blind.contains("We used the method")

# -- reviewer suggestion: citation-graph proximity ------------------------------
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox", "carol@tox", "dave@tox"])
  l.importPaper("10.1/genesis", "Genesis", @["system"])
  # alice's paper cites genesis
  let p1 = makePaper("P1", @["alice@tox"],
                     @[Citation(paperId: l.genesisDoi["10.1/genesis"])])
  l.submit(p1)
  for r in ["bob@tox", "carol@tox", "dave@tox"]:
    l.addReview(p1.id, Review(paperId: p1.id, reviewerId: r, verdict: rvAccept))
  var reg = l.pending[0]
  l.commit(reg)
  # bob's paper also cites genesis (co-citation with alice's), and p1: after
  # the first reviewed paper every paper must cite a reviewed one
  let p2 = makePaper("P2", @["bob@tox"],
                     @[Citation(paperId: l.genesisDoi["10.1/genesis"]),
                       Citation(paperId: p1.id)])
  l.submit(p2)
  for r in ["alice@tox", "carol@tox", "dave@tox"]:
    l.addReview(p2.id, Review(paperId: p2.id, reviewerId: r, verdict: rvAccept))
  reg = l.pending[0]
  l.commit(reg)
  # carol's paper cites both p1 and p2 -- who should review it?
  let p3 = makePaper("P3", @["carol@tox"],
                     @[Citation(paperId: p1.id), Citation(paperId: p2.id)])
  let suggestions = l.suggestReviewers(p3)
  check "suggests reviewers", suggestions.len > 0
  # alice and bob are authors of cited papers (score 3 each)
  # dave is a co-citing author (score 1)
  var found = false
  for s in suggestions:
    if s.id == "alice@tox" and s.score >= 3: found = true
  check "alice suggested with high score", found
  # carol (the author) is not suggested
  for s in suggestions:
    check "author not suggested", s.id != "carol@tox"

# -- send-back: reviewer requests amendments -------------------------------------
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox", "carol@tox", "dave@tox"])
  l.importPaper("10.2/genesis", "G", @["system"])
  let p = makePaper("Needs Work", @["alice@tox"],
                    @[Citation(paperId: l.genesisDoi["10.2/genesis"])])
  l.submit(p)
  # bob sends back for amendments
  l.addReview(p.id, Review(paperId: p.id, reviewerId: "bob@tox",
                           verdict: rvSendBack, comment: "fix the stats"))
  # carol accepts anyway
  l.addReview(p.id, Review(paperId: p.id, reviewerId: "carol@tox",
                           verdict: rvAccept))
  # dave accepts
  l.addReview(p.id, Review(paperId: p.id, reviewerId: "dave@tox",
                           verdict: rvAccept))
  # 2 accepts (bob sent back, doesn't count) -- not enough
  var reg = l.pending[0]
  check "send-back doesn't count as accept", not l.readyToCommit(reg)
  check "accept count is 2", reg.acceptCount() == 2

# -- reviewer assignment by rule --------------------------------------------------
block:
  var members: seq[string]
  for i in 1 .. 12: members.add "m" & $i & "@tox"
  var l = newLedger(1200, members)
  l.byRule = true
  l.drawSize = 4
  l.drawMin = 5
  l.importPaper("10.8/genesis", "G8", @["elder@tox"])
  let cites = @[Citation(paperId: l.genesisDoi["10.8/genesis"])]
  # m1 and m2 co-authored a committed paper: m2 is in conflict with m1's work
  let joint = makePaper("Joint", @["m1@tox", "m2@tox"], cites, fee = 0)
  l.papers[joint.id] = joint
  l.order.add joint.id

  let p = makePaper("Ruled", @["m1@tox"], cites & @[Citation(paperId: joint.id)])
  l.submit(p)
  let reg = l.pending[0]
  check "draw takes K candidates", reg.candidates.len == 4
  check "no author among candidates", "m1@tox" notin reg.candidates
  check "no co-author among candidates", "m2@tox" notin reg.candidates
  check "draw is reproducible", l.verifyDraw(reg)
  check "same paper, same draw",
    l.drawOrder(p, p.id, reg.height)[0 ..< 4] == reg.candidates
  let q = makePaper("Ruled, other", @["m1@tox"], cites & @[Citation(paperId: joint.id)])
  check "another paper, another order",
    l.drawOrder(q, q.id, reg.height) != l.drawOrder(p, p.id, reg.height)

  var outsider = ""
  for m in members:
    if m notin reg.candidates and m notin ["m1@tox", "m2@tox"]:
      outsider = m; break
  try:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: outsider, verdict: rvAccept))
    check "non-candidate cannot review", false
  except LedgerError:
    check "non-candidate cannot review", true
  l.addReview(p.id, Review(paperId: p.id, reviewerId: reg.candidates[0], verdict: rvAccept))
  check "candidate can review", l.pending[0].reviews.len == 1

  l.extendDraw(p.id)
  check "extension adds K more", l.pending[0].candidates.len == 8
  check "extension keeps the first draw", l.pending[0].candidates[0 ..< 4] == reg.candidates
  check "extended draw verifies", l.verifyDraw(l.pending[0])
  var forged = l.pending[0]
  forged.candidates[0] = outsider
  check "a swapped candidate fails verification", not l.verifyDraw(forged)

  # the review window: a dag-extend record is taken only once it has closed
  # with fewer than three reviews, and an extension opens a new one
  let opened = l.pending[0].drawnAt
  check "the extension opened a window", opened == l.now
  check "window closes after 21 days",
    l.pending[0].reviewDue(l) == opened + 21 * daySeconds
  check "early extension refused", l.whyNotExtend(p.id).len > 0
  var early = l
  try:
    discard early.applyRecord(extendRecord(p.id), first = false)
    check "early dag-extend record refused", false
  except LedgerError:
    check "early dag-extend record refused", true
  l.now = opened + 21 * daySeconds
  check "extension allowed when the window closes", l.whyNotExtend(p.id) == ""
  let before = l.pending[0].candidates.len
  discard l.applyRecord(extendRecord(p.id), first = false)
  check "dag-extend record widens the draw", l.pending[0].candidates.len > before
  check "a second record for the same deadline refused",
    l.whyNotExtend(p.id) == "the review window is still open"
  l.now += 21 * daySeconds
  for c in l.pending[0].candidates[1 ..< 3]:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: c, verdict: rvAccept))
  check "no extension once three have reviewed",
    l.whyNotExtend(p.id) == "it has its reviews"

block:
  var l = newLedger(300, @["a@tox", "b@tox", "c@tox"])
  l.byRule = true
  l.importPaper("10.9/genesis", "G9", @["elder@tox"])
  let p = makePaper("Too early", @["a@tox"],
                    @[Citation(paperId: l.genesisDoi["10.9/genesis"])])
  l.submit(p)
  check "small pool: paper waits undrawn", l.candidatesOf(p.id).len == 0
  try:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: "b@tox", verdict: rvAccept))
    check "no reviews while waiting", false
  except LedgerError:
    check "no reviews while waiting", true

# -- references, imports on demand, the reviewed-citation rule ---------------------
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox", "carol@tox", "dave@tox"])
  let refs = @[Reference(doi: "10.5555/Example.1"), Reference(text: "Smith (2019) A Book")]
  let white = makePaper("Whitepaper", @["alice@tox"], @[], references = refs)
  check "references are part of the id",
    white.id != makePaper("Whitepaper", @["alice@tox"], @[]).id
  check "DOI case does not change the id",
    white.id == makePaper("Whitepaper", @["alice@tox"], @[],
                          references = @[Reference(doi: "10.5555/example.1"), refs[1]]).id
  l.submit(white)                         # inaugural: nothing reviewed yet
  check "the inaugural paper needs no reviewed citation", l.pending.len == 1
  for r in ["bob@tox", "carol@tox", "dave@tox"]:
    l.addReview(white.id, Review(paperId: white.id, reviewerId: r, verdict: rvAccept))
  var reg = l.pending[0]
  check "no edges before the import", l.edgesOf(white).len == 0
  l.commit(reg)
  l.importPaper("10.5555/example.1", "Example", @["Ann Author", "Ben Author", "Cy Author"],
                @["0000-0002-1694-233X", "", ""])
  check "an import turns the reference into an edge", l.edgesOf(white).len == 1
  check "cited-by follows references", white.id in l.citedBy(l.genesisDoi["10.5555/example.1"])

  let onlyImported = makePaper("Second", @["bob@tox"], @[],
                               references = @[Reference(doi: "10.5555/example.1")])
  try:
    l.submit(onlyImported)
    check "after the inaugural paper, a reviewed citation is required", false
  except LedgerError:
    check "after the inaugural paper, a reviewed citation is required", true

  let second = makePaper("Second", @["bob@tox"], @[Citation(paperId: white.id)],
                         references = @[Reference(doi: "10.5555/example.1")])
  l.submit(second)
  for r in ["alice@tox", "carol@tox", "dave@tox"]:
    l.addReview(second.id, Review(paperId: second.id, reviewerId: r, verdict: rvAccept))
  reg = l.pending[0]
  let supply = block:
    var t = 0
    for _, v in l.balances: t += v
    for _, v in l.held: t += v
    t
  l.commit(reg)
  let after = block:
    var t = 0
    for _, v in l.balances: t += v
    for _, v in l.held: t += v
    t
  check "a three-author cited work creates no coins", after <= supply
  check "share held for the one ORCID iD", l.held.getOrDefault("0000-0002-1694-233X") > 0

# -- how a cited paper's share is split between its authors -------------------------
block:
  check "one author takes all", authorShares(1, 100) == @[100]
  check "two split evenly", authorShares(2, 100) == @[50, 50]
  check "first and last a quarter each, the rest half", authorShares(4, 100) == @[25, 25, 25, 25]
  check "five authors", authorShares(5, 120) == @[30, 20, 20, 20, 30]
  check "never more than the share", block:
    var ok = true
    for n in 1 .. 12:
      for share in [0, 1, 7, 10, 99]:
        var t = 0
        for x in authorShares(n, share): t += x
        if t > share: ok = false
    ok

# -- revisions: answering a send-back --------------------------------------------
block:
  let alice = newIdentity("0000-0002-1825-0097")
  let mallory = newIdentity("0000-0002-1694-233X")
  var l = newLedger(1000, @[alice.keyId, "bob@tox", "carol@tox", "dave@tox"])
  let refs = @[Reference(text: "Smith (2019) A Book")]
  let v1 = makePaper("Draft", @[alice.keyId], @[], content = "v1", references = refs)
  l.submit(v1)
  let seed = l.pending[0].seed
  l.addReview(v1.id, Review(paperId: v1.id, reviewerId: "bob@tox", verdict: rvSendBack))
  let v2 = makePaper("Draft", @[alice.keyId], @[], content = "v2", references = refs)
  try:
    l.revise(mallory.signRevision(v1.id, v2))
    check "only an author can revise", false
  except LedgerError:
    check "only an author can revise", true
  try:
    l.revise(alice.signRevision(v1.id,
      makePaper("Draft", @[alice.keyId, "carol@tox"], @[], content = "v2", references = refs)))
    check "a revision keeps the authors", false
  except LedgerError:
    check "a revision keeps the authors", true
  l.revise(alice.signRevision(v1.id, v2, response = "ab".repeat(32)))
  let reg = l.pending[0]
  check "the revision replaces the pending paper", reg.paper.id == v2.id
  check "same draw seed", reg.seed == seed
  check "revision counted, response kept", reg.revision == 1 and reg.responses == @["ab".repeat(32)]
  check "earlier reviews kept apart", reg.previous.len == 1 and reg.reviews.len == 0
  check "history of versions", reg.history == @[v1.id]
  l.addReview(v2.id, Review(paperId: v2.id, reviewerId: "bob@tox", verdict: rvAccept))
  check "the same reviewer reviews the new version", l.pending[0].reviews.len == 1
  for r in ["carol@tox", "dave@tox"]:
    l.addReview(v2.id, Review(paperId: v2.id, reviewerId: r, verdict: rvAccept))
  var done = l.pending[0]
  let bobBefore = l.balances["bob@tox"]
  l.commit(done)
  check "the revision is committed", l.isCommitted(v2.id) and not l.isCommitted(v1.id)
  check "the send-back review is paid once", l.balances["bob@tox"] == bobBefore + 1 * coinUnit
  let hist = "cd".repeat(32)
  try:
    l.recordHistory(v2.id, hist, mallory.keyId, mallory.sign(historyText(v2.id, hist)))
    check "only an author publishes the history", false
  except LedgerError:
    check "only an author publishes the history", true
  l.recordHistory(v2.id, hist, alice.keyId, alice.sign(historyText(v2.id, hist)))
  check "history appended to the accepted paper", l.histories[v2.id] == hist
  let named = "ef".repeat(32)
  let pub = "01".repeat(32)
  l.recordHistory(v2.id, named, alice.keyId, alice.sign(historyText(v2.id, named, pub)), pub)
  check "re-issued with names, the latest counts",
    l.histories[v2.id] == named and l.publications[v2.id] == pub

# -- field routing behind FIELD_MIN ----------------------------------------------
block:
  # twelve members; f1..f6 wrote in "the field" (papers citing seedA), the
  # rest elsewhere (citing seedB)
  var members: seq[string]
  for i in 1 .. 6: members.add "f" & $i & "@tox"
  for i in 1 .. 6: members.add "o" & $i & "@tox"
  var l = newLedger(1200, members)
  l.byRule = true
  l.drawSize = 3
  l.drawMin = 3
  l.importPaper("10.20/seed-a", "Seed A", @["ancient"])
  l.importPaper("10.20/seed-b", "Seed B", @["ancient"])
  let a = l.genesisDoi["10.20/seed-a"]
  let b = l.genesisDoi["10.20/seed-b"]
  var work: Table[string, PaperId]
  for m in members:
    let topic = if m.startsWith("f"): a else: b
    let q = makePaper("Work of " & m, @[m], @[Citation(paperId: topic)], fee = 0)
    l.papers[q.id] = q
    l.order.add q.id
    work[m] = q.id
  # a new paper must cite a reviewed one: it cites f2's work (and seed A)
  let p = makePaper("New in the field", @["f1@tox"],
                    @[Citation(paperId: a), Citation(paperId: work["f2@tox"])])
  l.fieldMin = 4                       # f2..f6 (five, after conflicts) suffice
  check "the field", l.fieldOf(p, l.order.len).len >= 6
  l.submit(p)
  let reg = l.pending[0]
  check "routed by field", reg.byField
  check "every candidate from the field", reg.candidates.allIt(it.startsWith("f"))
  check "field draw verifies", l.verifyDraw(reg)

  var l2 = l
  l2.pending.setLen 0
  l2.fieldMin = 10                     # the field is too small: everyone
  let p2 = makePaper("New in the field, small network", @["f1@tox"],
                     @[Citation(paperId: a), Citation(paperId: work["f2@tox"])])
  l2.submit(p2)
  check "below FIELD_MIN: the whole network", not l2.pending[0].byField

# -- IDEBT trust: bounded flow from the founders, the trust floor ------------------
block:
  let alice = newIdentity("0000-0002-1825-0097")
  let bob = newIdentity("0000-0002-1694-233X")
  var sybils: seq[Identity]
  for i in 0 ..< 20: sybils.add newIdentity("0000-0002-1825-0097")
  var l = newLedger(100, @[alice.keyId])
  l.recordEndorsement(alice.signEndorsement(bob.keyId, "2026-11-25"))
  for s in sybils: l.recordEndorsement(alice.signEndorsement(s.keyId, "2026-11-25"))
  # the sybils then endorse each other in a clique
  for x in sybils:
    for y in sybils:
      if x.keyId != y.keyId: l.recordEndorsement(x.signEndorsement(y.keyId, "2026-11-25"))
  let t = l.trustScores()
  var total, clique = 0'i64
  for k, v in t: total += v
  for s in sybils: clique += t.getOrDefault(s.keyId)
  check "trust is conserved", total <= trustUnit
  check "a clique holds no more than entered it",
    clique <= trustUnit * 90 div 100 * 20 div 21 + 1000
  check "bob and each sybil enter equally", t[bob.keyId] > 0
  try:
    l.recordEndorsement(bob.signEndorsement(bob.keyId, "2026-11-25"))
    check "no self-endorsement", false
  except LedgerError:
    check "no self-endorsement", true
  # withdrawal removes the edge
  l.recordEndorsement(alice.signEndorsement(bob.keyId, "2026-11-26", withdraw = true))
  check "withdrawn endorsement: no trust", l.trustScores().getOrDefault(bob.keyId) == 0
  check "trust as of an earlier point", l.trustScores(upTo = 1).getOrDefault(bob.keyId) > 0

  # the floor keeps unendorsed authors out of the draw
  var m = newLedger(400, @[alice.keyId, "b@tox", "c@tox", "d@tox"])
  m.importPaper("10.30/g", "G", @["old"])
  let lone = makePaper("Lone", @["e@tox"], @[Citation(paperId: m.genesisDoi["10.30/g"])], fee = 0)
  m.papers[lone.id] = lone
  m.order.add lone.id
  check "authors of committed papers are in the pool", "e@tox" in m.eligiblePool(m.order.len)
  m.trustFloor = 1
  check "with a floor, unendorsed authors are out", "e@tox" notin m.eligiblePool(m.order.len)
  check "founders hold trust", alice.keyId in m.eligiblePool(m.order.len)

# -- reproducibility: artifacts in the paper id, the attestation in the review ------
block:
  let data = @[Artifact(name: "twins.csv", address: "ab".repeat(32))]
  let a = makePaper("Repro", @["alice@tox"], @[], references = @[Reference(text: "x")],
                    artifacts = data)
  check "artifacts are part of the id",
    a.id != makePaper("Repro", @["alice@tox"], @[], references = @[Reference(text: "x")]).id
  let r1 = Review(paperId: a.id, reviewerId: "bob@tox", verdict: rvAccept)
  var r2 = r1
  r2.reproduced = "yes"
  check "the attestation is signed", r1.reviewText != r2.reviewText
  check "without it the signed text is unchanged", "reproduced" notin r1.reviewText

# -- warnings for citations of papers that are not current -----------------------
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox", "carol@tox", "dave@tox"])
  l.importPaper("10.40/g", "G", @["old"])
  let g = l.genesisDoi["10.40/g"]
  let bad = makePaper("Flawed", @["alice@tox"], @[Citation(paperId: g)], fee = 0)
  l.papers[bad.id] = bad
  l.order.add bad.id
  l.addStatusEdge(StatusEdge(kind: skRetracts, target: bad.id, issuers: @["alice@tox"],
                             reason: "data error"))
  let p = makePaper("Cites it", @["bob@tox"], @[Citation(paperId: bad.id)])
  let w = l.citationWarnings(p)
  check "a retracted citation is flagged", w.len == 1 and "retracted" in w[0] and "Flawed" in w[0]
  check "a current citation is not",
    l.citationWarnings(makePaper("Fine", @["bob@tox"], @[Citation(paperId: g)])).len == 0

# -- reviewer pay: 20% more for a reproduced review ---------------------------------
block:
  var l = newLedger(1000, @["alice@tox", "bob@tox", "carol@tox", "dave@tox"])
  let p = makePaper("Pay weights", @["alice@tox"], @[], references = @[Reference(text: "x")])
  l.submit(p)
  var rb = Review(paperId: p.id, reviewerId: "bob@tox", verdict: rvAccept, reproduced: "yes")
  l.addReview(p.id, rb)
  for r in ["carol@tox", "dave@tox"]:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: r, verdict: rvAccept))
  let (b0, c0) = (l.balances["bob@tox"], l.balances["carol@tox"])
  var reg = l.pending[0]
  l.commit(reg)
  let bob = l.balances["bob@tox"] - b0
  let carol = l.balances["carol@tox"] - c0
  check "a reproduced review earns exactly 20% more", bob * 10 == carol * 12
  check "coins shown with decimals", formatCoins(2_750_000) == "2.75" and
    formatCoins(10 * coinUnit) == "10" and formatCoins(-500_000) == "-0.5"

# -- faucet on a signed ledger: the key itself, once per ORCID iD -----------------
block:
  let ann = newIdentity("0000-0002-1825-0097")
  let ann2 = newIdentity("0000-0002-1825-0097")          # a second key, same ORCID iD
  let mal = newIdentity("0000-0002-1694-233X")
  var l = newLedger(100, @["f@tox"])
  l.requireSignatures = true
  for x in [ann, ann2, mal]: l.recordDeclaration(x.declare("2026-11-25"))
  let supply0 = l.supply
  try:
    l.faucet(ann.keyId, mal.sign(faucetText(ann.keyId)))
    check "a faucet claim for someone else is refused", false
  except LedgerError:
    check "a faucet claim for someone else is refused", true
  l.faucet(ann.keyId, ann.sign(faucetText(ann.keyId)))
  check "the key's own claim is paid", l.balances[ann.keyId] == faucetAmount
  check "the supply records the minting", l.supply == supply0 + faucetAmount
  try:
    l.faucet(ann2.keyId, ann2.sign(faucetText(ann2.keyId)))
    check "once per ORCID iD, not per key", false
  except LedgerError:
    check "once per ORCID iD, not per key", true
  try:
    l.faucet("nobody", "")
    check "only declared keys", false
  except LedgerError:
    check "only declared keys", true

# -- reserved fees, the no-edge pool, splits between cited papers -------------------
block:
  var l = newLedger(60, @["alice@tox", "bob@tox", "carol@tox", "dave@tox"])   # 15 each
  let refs = @[Reference(text: "a book")]
  let a1 = makePaper("First", @["alice@tox"], @[], references = refs)
  l.submit(a1)                                       # reserves 10 of alice's 15
  check "a fee is reserved while under review", l.available("alice@tox") == 5 * coinUnit
  try:
    l.transfer("alice@tox", "zed@tox", 6 * coinUnit)
    check "reserved coins cannot be transferred", false
  except LedgerError:
    check "reserved coins cannot be transferred", true
  try:
    l.submit(makePaper("Second", @["alice@tox"], @[], references = refs))
    check "nor pay a second fee", false
  except LedgerError:
    check "nor pay a second fee", true
  # a revision replaces the reserved paper: its own reservation does not count
  let alice = newIdentity("0000-0002-1825-0097")
  var m = newLedger(60, @[alice.keyId, "bob@tox", "carol@tox", "dave@tox"])
  let v1 = makePaper("Rev", @[alice.keyId], @[], content = "v1", references = refs)
  m.submit(v1)
  m.addReview(v1.id, Review(paperId: v1.id, reviewerId: "bob@tox", verdict: rvSendBack))
  let v2 = makePaper("Rev", @[alice.keyId], @[], content = "v2", references = refs)
  m.revise(alice.signRevision(v1.id, v2))
  check "a revision is not refused for the fee it replaces", m.pending[0].paper.id == v2.id
  # the inaugural paper cites nothing on the DAG: its cited share is pooled
  for r in ["bob@tox", "carol@tox", "dave@tox"]:
    l.addReview(a1.id, Review(paperId: a1.id, reviewerId: r, verdict: rvAccept))
  let pool0 = l.balances.getOrDefault(commonPoolId)
  var reg = l.pending[0]
  l.commit(reg)
  check "with nothing on the DAG to pay, the cited share is pooled",
    l.balances.getOrDefault(commonPoolId) == pool0 + 7 * coinUnit
  check "and acceptance never leaves a negative balance", l.balances["alice@tox"] >= 0
  var total = 0
  for _, v in l.balances: total += v
  for _, v in l.held: total += v
  for _, v in l.heldReviews: total += v
  check "no coin is lost", total == l.supply

# -- withdrawal: an author takes a paper out of review ------------------------------
block:
  let alice = newIdentity("0000-0002-1825-0097")
  let mal = newIdentity("0000-0002-1694-233X")
  var l = newLedger(60, @[alice.keyId, "bob@tox", "carol@tox", "dave@tox"])
  let p = makePaper("To withdraw", @[alice.keyId], @[], references = @[Reference(text: "x")])
  l.submit(p)
  check "fee reserved", l.available(alice.keyId) == 5 * coinUnit
  try:
    l.withdraw(p.id, mal.keyId, mal.signWithdrawal(p.id))
    check "only an author can withdraw", false
  except LedgerError:
    check "only an author can withdraw", true
  let before = l.balances[alice.keyId]
  l.withdraw(p.id, alice.keyId, alice.signWithdrawal(p.id))
  check "withdrawn: out of review", l.pending.len == 0 and p.id in l.withdrawn
  check "the reservation is released, nothing charged",
    l.available(alice.keyId) == 15 * coinUnit and l.balances[alice.keyId] == before
  try:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: "bob@tox", verdict: rvAccept))
    check "no reviews after withdrawal", false
  except LedgerError:
    check "no reviews after withdrawal", true

# -- the DAG funder: genesis allocation, the treasury under a funders' quorum ------
block:
  let f1 = newIdentity("0000-0002-1825-0097")
  let f2 = newIdentity("0000-0002-1694-233X")
  let f3 = newIdentity("0000-0001-5109-3700")
  let buyer = newIdentity("0000-0002-9079-593X")
  var l = newLedger(60, @["bob@tox", "carol@tox", "dave@tox"],
                    @[f1.keyId, f2.keyId, f3.keyId], 500)
  check "the funders' allocation is in the treasury", l.balances[treasuryId] == 500 * coinUnit
  check "on top of the founders' supply", l.supply == 560 * coinUnit and
    l.balances["bob@tox"] == 20 * coinUnit
  check "the default quorum is a majority", l.funderQuorum == 2
  # the common pool is the treasury: an inaugural paper's cited share lands there
  let p = makePaper("Inaugural", @["bob@tox"], @[], references = @[Reference(text: "x")])
  l.submit(p)
  l.founders.add "erin@tox"
  for r in ["carol@tox", "dave@tox", "erin@tox"]:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: r, verdict: rvAccept))
  var reg = l.pending[0]
  l.commit(reg)
  check "unclaimable shares go to the treasury", l.balances[treasuryId] == 507 * coinUnit
  # selling coins: a quorum of funders signs a transfer from the treasury
  let amount = 50 * coinUnit
  let sig1 = (f1.keyId, f1.signTransfer(treasuryId, buyer.keyId, amount, 1))
  let sig2 = (f2.keyId, f2.signTransfer(treasuryId, buyer.keyId, amount, 1))
  let fake = (buyer.keyId, buyer.signTransfer(treasuryId, buyer.keyId, amount, 1))
  try:
    l.signedTransfer(treasuryId, buyer.keyId, amount, 1, [sig1])
    check "one funder alone cannot spend the treasury", false
  except LedgerError:
    check "one funder alone cannot spend the treasury", true
  try:
    l.signedTransfer(treasuryId, buyer.keyId, amount, 1, [sig1, sig1, fake])
    check "repeats and non-funders do not make a quorum", false
  except LedgerError:
    check "repeats and non-funders do not make a quorum", true
  l.signedTransfer(treasuryId, buyer.keyId, amount, 1, [sig1, sig2])
  check "a quorum of funders sells coins", l.balances[buyer.keyId] == amount
  try:
    l.signedTransfer(treasuryId, buyer.keyId, amount, 1, [sig1, sig2])
    check "a transfer cannot be replayed", false
  except LedgerError:
    check "a transfer cannot be replayed", true
  # an ordinary transfer: the account's own key
  l.signedTransfer(buyer.keyId, "bob@tox", coinUnit, 1,
                   [(buyer.keyId, buyer.signTransfer(buyer.keyId, "bob@tox", coinUnit, 1))])
  check "a key transfers its own coins", l.balances[buyer.keyId] == amount - coinUnit

# -- the treasury council: most cited authors who stood, once the DAG is mature ------
block:
  let f = newIdentity("0000-0002-1825-0097")
  let a1 = newIdentity("0000-0002-1694-233X")
  let a2 = newIdentity("0000-0001-5109-3700")
  let a3 = newIdentity("0000-0002-9079-593X")
  var l = newLedger(300, @[a1.keyId, a2.keyId, a3.keyId, "bob@tox", "carol@tox", "dave@tox"],
                    @[f.keyId], 100)
  for x in [a1, a2, a3]: l.recordDeclaration(x.declare("2026-11-25"))
  l.councilSeats = 2
  l.councilQuorum = 1
  l.councilFrom = 2
  l.genesisAt = 1000
  l.now = 1000
  proc accept(l: var Ledger; p: Paper) =
    l.submit(p)
    for r in ["bob@tox", "carol@tox", "dave@tox"]:
      l.addReview(p.id, Review(paperId: p.id, reviewerId: r, verdict: rvAccept))
    var reg = l.pending[0]
    l.commit(reg)
  let p1 = makePaper("One", @[a1.keyId], @[], references = @[Reference(text: "x")])
  l.accept(p1)
  let p2 = makePaper("Two", @[a2.keyId], @[Citation(paperId: p1.id)])
  l.accept(p2)
  let p3 = makePaper("Three", @[a3.keyId, a1.keyId],
                     @[Citation(paperId: p1.id), Citation(paperId: p2.id)])
  l.accept(p3)                        # a1 citing p1 here is a self-citation
  try:
    l.stand(a1.keyId, 0, a1.sign(standText(a1.keyId, 0)))
    check "one cannot stand for the current term", false
  except LedgerError:
    check "one cannot stand for the current term", true
  for x in [a1, a2, a3]: l.stand(x.keyId, 1, x.sign(standText(x.keyId, 1)))
  check "during term 0 the funders hold the treasury", not l.treasurySigners().council
  let counts = l.citationCounts(0, 10_000)
  check "self-citations do not count", counts.getOrDefault(a1.keyId) == 1 and
    counts.getOrDefault(a2.keyId) == 1
  l.now = l.termStart(1) + 5
  let (keys, quorum, council) = l.treasurySigners()
  check "from term 1 the council holds it", council and quorum == 1 and
    keys.len == 2 and a3.keyId notin keys
  let amt = coinUnit
  try:
    l.signedTransfer(treasuryId, "bob@tox", amt, 1,
                     [(f.keyId, f.signTransfer(treasuryId, "bob@tox", amt, 1))])
    check "the funder no longer spends it", false
  except LedgerError:
    check "the funder no longer spends it", true
  l.signedTransfer(treasuryId, "bob@tox", amt, 1,
                   [(a2.keyId, a2.signTransfer(treasuryId, "bob@tox", amt, 1))])
  check "a council quorum spends it", true
  # an immature network keeps the funders even in later terms
  var y = newLedger(60, @["bob@tox"], @[f.keyId], 10)
  y.genesisAt = 1000
  y.now = y.termStart(3)
  check "too few reviewed papers: still the funders", not y.treasurySigners().council

# -- faucet coins pay only one's own fees ----------------------------------------
block:
  var l = newLedger(60, @["bob@tox", "carol@tox", "dave@tox"])
  l.faucet("newbie@tox")
  try:
    l.transfer("newbie@tox", "farm@tox", coinUnit)
    check "faucet coins cannot be transferred", false
  except LedgerError:
    check "faucet coins cannot be transferred", true
  l.transfer("bob@tox", "newbie@tox", 10 * coinUnit)
  let p = makePaper("Newbie", @["newbie@tox"], @[], references = @[Reference(text: "x")])
  l.submit(p)
  for r in ["bob@tox", "carol@tox", "dave@tox"]:
    l.addReview(p.id, Review(paperId: p.id, reviewerId: r, verdict: rvAccept))
  var reg = l.pending[0]
  l.commit(reg)
  check "faucet coins pay the fee first", l.feeCredit.getOrDefault("newbie@tox") == 0 and
    l.balances["newbie@tox"] == 5 * coinUnit
  l.transfer("newbie@tox", "farm@tox", 5 * coinUnit)
  check "the rest is the author's own to transfer", l.balances["farm@tox"] == 5 * coinUnit

# -- preprints: posted without review, outside the DAG -------------------------------
block:
  var l = newLedger(60, @["bob@tox", "carol@tox", "dave@tox"])
  l.faucet("newbie@tox")
  let supply = l.supply
  let pre = makePaper("A preprint", @["newbie@tox"], @[], content = contentHash("draft"), print = textPrint("draft"))
  l.postPreprint(pre)
  check "a preprint needs no DAG citation and pays the treasury",
    l.isPreprint(pre.id) and l.balances[treasuryId] == preprintFee and
    l.balances["newbie@tox"] == faucetAmount - preprintFee and
    l.feeCredit["newbie@tox"] == faucetAmount - preprintFee
  check "it is not on the DAG", not l.isCommitted(pre.id) and l.papers.len == 0
  var total = 0
  for _, v in l.balances: total += v
  check "no coin made or lost", total == supply
  try:
    l.postPreprint(pre)
    check "the same preprint only once", false
  except LedgerError:
    check "the same preprint only once", true
  check "without its text's hash, refused",
    l.validatePreprint(makePaper("No text", @["bob@tox"], @[])).len > 0
  check "a stranger cannot post", l.validatePreprint(makePaper("X", @["stranger@tox"], @[],
    content = contentHash("x"), print = textPrint("x"))).len > 0
  # a reviewed paper cannot cite it as an edge: it pays nobody
  check "a submission cannot cite a preprint as an edge",
    l.validate(makePaper("Cites it", @["bob@tox"], @[Citation(paperId: pre.id)])).len > 0
  # the same paper can still go to review
  let inaugural = makePaper("A preprint", @["newbie@tox"], @[],
                            content = contentHash("draft"), print = textPrint("draft"),
                            references = @[Reference(text: "Nakamoto 2008")])
  l.transfer("bob@tox", "newbie@tox", 10 * coinUnit)
  l.submit(inaugural)
  check "a preprinted paper can be submitted for review", l.pending.len == 1
  # at most preprintsPerMonth in 30 days, per first author
  l.transfer("carol@tox", "bob@tox", 15 * coinUnit)
  for i in 1 .. preprintsPerMonth:
    l.postPreprint(makePaper("Burst " & $i, @["bob@tox"], @[], content = contentHash($i)))
  check "the monthly limit holds", l.validatePreprint(makePaper("One more", @["bob@tox"], @[],
    content = contentHash("more"), print = textPrint("more"))).startsWith("at most")
  l.now += monthSeconds + 1
  check "and lifts after 30 days", l.validatePreprint(makePaper("One more", @["bob@tox"], @[],
    content = contentHash("more"), print = textPrint("more"))) == ""
  # signed ledgers: every author signs off first
  let a = newIdentity("0000-0002-1825-0097")
  let b = newIdentity("0000-0002-1694-233X")
  var s = newLedger(60, @[a.keyId, b.keyId])
  s.requireSignatures = true
  s.recordDeclaration(a.declare("2026-11-26"))
  s.recordDeclaration(b.declare("2026-11-26"))
  let two = makePaper("Two authors", @[a.keyId, b.keyId], @[], content = contentHash("t"), print = textPrint("t"))
  s.recordSignoff(a.signSignoff(two.id))
  check "a co-author's missing sign-off blocks it",
    s.validatePreprint(two).startsWith("missing sign-off")
  s.recordSignoff(b.signSignoff(two.id))
  s.postPreprint(two)
  check "signed off by both, posted", s.isPreprint(two.id)

# -- self-citations pay the treasury, not the author ---------------------------------
block:
  let ann = newIdentity("0000-0002-1825-0097")
  let ann2 = newIdentity("0000-0002-1825-0097")       # Ann's second key, same ORCID iD
  let ben = newIdentity("0000-0002-1694-233X")
  var l = newLedger(600, @["bob@tox", "carol@tox", "dave@tox", ann.keyId, ann2.keyId, ben.keyId])
  for x in [ann, ann2, ben]: l.recordDeclaration(x.declare("2026-11-26"))
  proc accept(l: var Ledger; p: Paper) =
    l.submit(p)
    for r in ["bob@tox", "carol@tox", "dave@tox"]:
      l.addReview(p.id, Review(paperId: p.id, reviewerId: r, verdict: rvAccept))
    var reg = l.pending[0]
    l.commit(reg)
  let first = makePaper("Ann's first", @[ann.keyId], @[], references = @[Reference(text: "x")])
  l.accept(first)
  let cited = defaultFee * 70 div 100
  # Ann cites herself: the same key
  var before = (l.balances[ann.keyId], l.balances.getOrDefault(treasuryId))
  l.accept(makePaper("Ann again", @[ann.keyId], @[Citation(paperId: first.id)]))
  check "the same key: the share goes to the treasury",
    l.balances[ann.keyId] == before[0] - defaultFee and
    l.balances[treasuryId] == before[1] + cited
  # Ann's other key, same ORCID iD: still herself
  before = (l.balances[ann.keyId], l.balances.getOrDefault(treasuryId))
  l.accept(makePaper("Ann, new key", @[ann2.keyId], @[Citation(paperId: first.id)]))
  check "another key of the same ORCID iD: still the treasury",
    l.balances[ann.keyId] == before[0] and l.balances[treasuryId] == before[1] + cited
  # Ben cites Ann: Ann is paid
  before = (l.balances[ann.keyId], l.balances.getOrDefault(treasuryId))
  l.accept(makePaper("Ben", @[ben.keyId], @[Citation(paperId: first.id)]))
  check "someone else's citation pays the author", l.balances[ann.keyId] == before[0] + cited
  # an imported work of Ann's, by ORCID iD: her own citation of it pays nobody
  l.importPaper("10.1/ann-old", "Ann's old paper", @["Ann"], @["0000-0002-1825-0097"])
  let old = l.genesisDoi["10.1/ann-old"]
  before = (l.balances[ann.keyId], l.balances.getOrDefault(treasuryId))
  l.accept(makePaper("Ann cites her old work", @[ann.keyId],
                     @[Citation(paperId: old), Citation(paperId: first.id)]))
  check "her imported work, cited by her: the treasury",
    l.balances[ann.keyId] == before[0] - defaultFee and
    l.balances[treasuryId] == before[1] + cited and l.held.len == 0

if fails > 0:
  echo $fails, " FAILURES"
  quit 1
echo "all ok"
