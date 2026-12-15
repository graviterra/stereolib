# Research notes

[**Manuscript and verification archive**](../manuscript/) · [16-page introduction](../manuscript/original/manuscript.pdf) · [Integrated draft](../manuscript/integrated/manuscript.pdf) · [Supplementary datasets](../manuscript/supplements/)

**[Ten studies on ring geometry](geometry/)** · Try [identifying a ring from tied matches](https://www.graviterra.org/stereolib#sl-counts), [reconstruct a missing squared distance](geometry/choice/) or [check whether local matches fit together](geometry/path/). Each study has a replay guide, a download and links to the relevant Lean statements.

Start with a question. Each PDF develops one result and its assumptions. The linked reports and replays show how to check the examples. These are working research notes. A written proof, a Lean theorem and a molecular calculation supply different kinds of evidence.

[**Download research packages**](packages/) · [Project home](../../README.md) · [Full proof status](../../RING_STATUS.md) · [All molecular reports](../papers/) · [Evaluator guide](../ring-evaluator.md)

**[The mathematics behind Stereolib](mathematics.md)** connects the notes to the longer papers, formal results and earlier mathematics. Start with a question about symmetry, motion, information or the meaning of a descriptor.

[**Which results have precedents?**](novelty/) Read the comparison with earlier work, including a [proposed answer to a question about empty lattice simplices](novelty/brief.md#1-a-proposed-answer-to-a-published-question) and the assumptions behind each claim.

## Which local choices can fit together?

**[When every small set of ring orientations fits](cages-note.pdf)** Five turns on 21 carbon atoms force a collision. Any four fit. In longer strips, the minimum distance between nonbonded carbons determines whether tests on pairs of turns suffice. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-theorems.zip) · [Try all five releases](https://www.graviterra.org/stereolib#sl-turns) · [Lean](../../TetraStereo/Combinatorics/HexagonResults.lean)

**[When every ring closes but the molecule cannot](overlap-note.pdf)** In a fixed projection of a C₆₈H₁₀₂ model, each pair of paths can close with every alkene E. The three required cap separations disagree. Site 8 must be Z in a complete placement. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-overlap.zip) · [Rotate the bridges](https://www.graviterra.org/stereolib#sl-bridges) · [Pascal coordinate studies](../papers/pascal-bridges.md)

## What can the same readings conceal?

**[One binary decoder, every rank gap](one-decoder.pdf)** Swapping two endpoints doubles or halves the number of lattice classes. At 64 vertices per side, all gaps from 1 to 25 occur at 125 edges with the same decoder and vertex degrees. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/one-decoder.zip) · [Swap endpoints](https://www.graviterra.org/stereolib#sl-swap)

**[Missing lattice classes in ring sign systems](seam-note.pdf)** For each power of two h ≥ 4, one binary space gives both the lattice quotient and the rank gap. The largest gap in this family is ⌊(2h − 3)/5⌋. The common complement gives exact binary coverage. Realizing an appropriate complement by equations remains open. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seam.zip)

**[What the observed signs cannot determine](mate-note.pdf)** With hidden arms, the observed columns can stay identical across any finite list of requested finite abelian quotient groups. A four-port question controls whether the construction can extend to fully paired systems. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/mate.zip)

**[How many hidden signs does a parity test need?](centers-note.pdf)** Eight visible signs give the first separation between the cost of representing a binary affine relation and the cost of giving every allowed word a unique witness. The minimum budgets in the separating example are three and four. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/centers.zip)

**[When 64 sign words give 92 solutions](triples-note.pdf)** For three equal triple products, three hidden signs force 28 double witnesses among 64 allowed words. A counting rule corrects the resulting bias. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/triples.zip)

**[A graph test for minimal sign equations](lengths-note.pdf)** The sums and absolute differences of coefficient magnitudes form a graph. Connectivity forces the standard solution pattern for minimal equations on disjoint triples. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/lengths.zip)

**[What pairwise measurements can recover](joint-note.pdf)** Mean and covariance recover a full affine slice of a finite product. A hidden sign can conceal a triene parity condition from every pairwise measurement. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/joint.zip)

**[Beyond three quarters of a binary cube](nonnested-note.pdf)** On a path of equal score increments with unique scores throughout the cube at the visited points, exceeding three quarters of the binary span leaves at most one independent parity constraint on the grouped positions. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/nonnested.zip)

## Which lattice groups are possible?

**[Ten sites and the ninth dimension](sixth-note.pdf)** In dimension nine, an empty lattice simplex admits exactly the finite abelian quotient groups generated by at most five elements. A related zero-sum problem needs six labels in the worst case precisely at moduli 19 and 31. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sixth.zip)

**[Which groups occur in empty simplices?](nine-note.pdf)** Prime-by-prime ranks characterize the possible quotient groups in dimensions 1–8, 10–19 and 35–41. The companion study covers dimension nine. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/nine.zip)

**[What residues determine about integer points](reslift-note.pdf)** Residue representatives recover the affine span of the integer points in a convex set. A reduction to zero sums bounds the deficit in maximal cyclicity rank of empty simplices logarithmically. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/lengths.zip)

## Where should the next measurement go?

[Try the five lamps](https://www.graviterra.org/stereolib#sl-probes) and [inspect the calculation](../papers/matched-sign-probes.md). For two specific systems one measurement chosen after seeing a nonzero pattern can replace three fixed positions.

**[Why six witnesses suffice](rankseven-note.pdf)** With three hidden bits, every nonzero class killed by two has a shortest certificate of six rows in the fully paired model. Extra unobserved signs allow eight. The two 64-sign examples agree even at all ten observed positions. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/rankseven.zip)

**[When six solutions suffice](individual-note.pdf)** A construction from binary codes explains why short generators alone do not bound the cost of representing a particular class. The real sign equations impose further restrictions. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/individual.zip)

**[A relation forced by real sign equations](fibers-note.pdf)** When all corrections occur on a central subspace under the stated slice assumptions, the real equations force an additive relation that can fail in the binary model. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/fibers.zip)

## When does an accurate prediction have to be perfect?

**[Why six failures need seven hidden bits](sixcircuit-note.pdf)** For fully paired systems through four hidden bits, an affine rule predicting the complete pinned row correctly more than nine times in sixteen forces a cycle and perfect prediction. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sixcircuit.zip)

**[When two parity patterns need seven hidden bits](phasecover-note.pdf)** When an affine prediction works on a hyperplane, a change of the odd cycle between two maximal ordinary split sets needs at least seven hidden bits. The proof also gives a balance law for partitions into subcubes. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/phasecover.zip)

**[When a progression forces a binary counter](monophase-note.pdf)** When no repeated score touches an edge, a path filling the binary span of the step masks forces every allowed move to be a carry on blocks of positions. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/monophase.zip)

**[What half the readings determine](halfcover-note.pdf)** Through four hidden bits, exact affine prediction on one reading hyperplane forces a cycle. A separate identity recovers individual weights from the sums on cells of a cube partition. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/halfcover.zip)

**[When half the readings suffice](tennext-note.pdf)** In the full sign model with a unique correction, an agreement rate strictly above 9/16 is 5/8, 3/4 or perfect. All three possibilities occur in that model. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/tennext.zip)

## Which signs can be removed from a path?

**[When every internal sign is free](collapse-note.pdf)** Through three hidden bits, an all-odd equation modulo eight forces shared signs to reverse independently. Removing them preserves the rank gap and the parity question at every denominator. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/collapse.zip)

**[A finite bound for the last internal sign](influence-note.pdf)** The common orientation argument bounds the reduced search by 15 readings for five reversal labels and 19 for six. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/influence.zip)

**[Reciprocity in ring signings](singleton-note.pdf)** Disjoint changes of zero charge have reciprocal effects under the first parity test, even if a reading has several realizations. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/reciprocity.zip)

**[Which signs inside a path can matter?](spectrum-note.pdf)** The number of internal signs that resist independent reversal is bounded by the hidden dimension alone in path forests passing the first test. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/path-sign.zip)

## Can linear equations recover the readings exactly?

**[One sign shared by three sites forces odd parity](port-note.pdf)** If one sign is shared at three distinct sites, a short list of signings certifies an odd integer point. With all arms observed, a smallest failure through binary excess three must reduce to paths. [Formal scope](../../RING_STATUS.md#when-three-sites-share-a-sign) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-sign.zip)

**[The same four readings lead to 8, 12 or 16 signings](../papers/three-sign-tables.md)** Explore all 256 three-site tables. In 192 cases the readings survive but the number of explanations changes. [Try it](https://www.graviterra.org/stereolib#sl-three) · [Check the counts](../../validation/ring-chronology/check_three_sign_tables.py)

## Can the whole tree fail when every piece passes?

**[When every proper piece preserves parity](join-note.pdf)** Two systems agree on all 512 visible words, both ranks and a cyclic group of order 16. An element of that group is 0 in one system and 8 in the other. It decides whether an integer point can have odd sum. The tree construction uses hidden arms. [Worked comparison and open question](../../RING_STATUS.md#when-every-piece-passes) · [Four replays](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/join-parity.zip)

**[Two bits across a ring cut](two-bit-note.pdf)** When every arm is observed and each even reading lifts uniquely up to reversal, two bits is the least information shared across any split. Equality identifies the splits that allow exact reconstruction from smaller pieces. The same fourteen-site factors admit three wirings with different decompositions. [Replay the factorizations](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/mixed-closure.zip)

**[Which hidden signs must change together?](mixed-note.pdf)** The extended proof bounds the size of a reduced system at binary excess three. The maximum needed for the search is 115 sites, or 92 with the specified redrawing. [Bounds and assumptions](../../RING_STATUS.md#what-full-observation-changes) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/mixed-closure.zip)

**[How a six-row failure spreads through a ring](paired-note.pdf)** At binary excess three the real and binary ranks agree through ten sites. [Ten Lean checks](../../TetraStereo/Combinatorics/ContactSextetMatch.lean) concern local substitutions and patterns. The global exclusion uses a written proof and [finite computations](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/paired-sextet.zip).

## Can we infer hidden switches from every possible answer?

**[The same ring readings without shared signs](seven-note.pdf)** Under the linear sign model, exactly three seven-site families give one opposite pair of hidden rows per even pattern and none per odd pattern. A computer-assisted proof classifies them up to site permutations, exchanges within sites and sign switches. Section 13 shows how to recover the hidden signs by choosing which full signings to observe. [Replay the census and recovery tests](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/cut-compression.zip)

**[Seven readings, fourteen signs and six witnesses](columns-note.pdf)** Two seven-site equations share the entire answer table of an ordinary cycle. One allows all sign assignments on every pair of sites. The other has two exceptions. [Two sites or seven?](probe-placement.md) · [Download the lamp experiment, replay and coordinates](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seven-columns.zip)

**[Replacing part of a ring by its exact covers](rigid-note.pdf)** A fragment can be replaced when its partial sums cover the compatible readings exactly once. The proof rules out a four-site fragment in a smallest exception. The seven-site examples above settle the existence question left open in this note. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/rigid-signs.zip)

## What can four reports tell us together?

**[Four reports cancel. One site stands out.](quartets-note.pdf)** On a 96-carbon ring, 31 of 32 depth outcomes allow an even split of E and Z at every site. One forces all four reports to agree at site 1. [Try it](https://www.graviterra.org/stereolib#sl-quartets) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-quartets.zip)

**[The algebra of four-point sums and hidden signs in rings](algebra-note.pdf)** Quadratic sign rules force a cycle through eight sites. The seven-site counterexamples have higher degree. [The two bounds](../../RING_STATUS.md#how-far-from-a-cycle) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/algebra-rings.zip)

**[Sharp four-point bounds and the hidden signs of rings](limit-note.pdf)** How many output sums are possible when four binary inputs cancel? The exact minimum for five output bits can be 16, 17 or 21 depending on input dimension. [Assumptions and table](../../RING_STATUS.md#the-question-under-unique-depth-assignments) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/dillon-limit.zip)

**[Four-point sums and the uniqueness of ring lifts](unique-note.pdf)** If each report fixes its depth signs up to reversal, a parity failure requires a forest of at least seven trees. The six-site classification uses 493,457 search states. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/unique-sections.zip)

## Can six E/Z letters and two comparisons reveal the whole pattern?

**[Eight questions for 161 depth assignments](readings-note.pdf)** Three patterns share all eight letters. Keeping six and comparing depth signs twice identifies every pattern on this drawing. [Try the example](https://www.graviterra.org/stereolib#sl-readings) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/depth-readings.zip)

## When can a parity test accept an impossible report?

**[Parity on the original ring](direct-note.pdf)** Any seven letters determine the eighth. An integer test can lose that rule, even when every site participates. The note also studies which checks can be kept without adding sites. [Evidence and scope](../../RING_STATUS.md#eight-questions-for-161-depth-assignments) · [Replay 289 coordinate records](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/direct-sections.zip)

**[Which parity checks survive ring closure?](full-note.pdf)** Two drawings permit the same 128 strings. On one drawing a shortcut admits all 256. The general theorem classifies the checks that can survive when extra independent sites are allowed. [Try the eight letters](https://www.graviterra.org/stereolib#sl-parity) · [How it works](parity-test.md) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-shadow.zip)

**[When parity forgets ring closure](entropy-note.pdf)** Two drawings of one 384-carbon ring allow the same 32 E/Z strings. A check using integer sums modulo two accepts exactly 32 on the first and 8,192 on the second. [Why the extra answers appear](../../RING_STATUS.md#when-parity-forgets-ring-closure) · [Reproduce all 103 coordinate records](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/direct-entropy.zip)

## What if the source drawing is missing?

**[One flexible choice saves six readings](last-note.pdf)** For two registered 32-site drawings there are 766 possible reports. A fixed plan needs 16 readings. Choosing just the last site after seeing nine letters brings that down to ten. [Try it](https://www.graviterra.org/stereolib#sl-last) · [Proof and data](last-reading.md) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/last-reading.zip)

**[How complex must the hidden signs be?](walsh-note.pdf)** One 32-site drawing admits all eight patterns on any three sites. Only 512 complete reports fit. Twelve shared binary frequencies suffice and eleven cannot work. [Compiler](../../tools/walsh_ring_closure.py) · [Scope of verification](../../RING_STATUS.md#two-drawings-and-one-flexible-reading) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/two-sign-extension.zip)

## Where should we start reading a ring?

**[When eight readings tell us more than 21](window-note.pdf)** Three starting sites let eight consecutive letters identify all 32. If you have to accept any known starting position, 22 letters guarantee recovery. The study also gives the sharp lengths for one, two and three copying errors. [Try it](https://www.graviterra.org/stereolib#sl-window) · [Proof and data](ring-windows.md) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-windows.zip)

**[What a second sign can encode](sparse-note.pdf)** Keeping only the difference between two depth signs preserves every individual letter. One such equation accepts 15 reports for seven sites. Keeping both signs allows an equation that accepts just the intended eight. [Try seven letters](https://www.graviterra.org/stereolib#sl-signs) · [Worked example](second-sign.md) · [Lean proof](../../TetraStereo/Combinatorics/ContactCoverage.lean) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sparse-frontier.zip)

## Can a ring correct a copying error?

**[Perfect codes on a single ring](flow-note.pdf)** A projected ring with 23 double bonds admits 4,096 assignments. Each of the 8,388,608 possible reports is within three changes of exactly one allowed assignment. [Try the decoder](https://www.graviterra.org/stereolib#sl-repair) · [Explore all three designs](ring-codes.md) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/flow-closure.zip)

**[What can one ring closure enforce?](code-note.pdf)** Two drawings of an 84-carbon ring agree on every pairwise test of the letters. One allows eight complete assignments, the other sixteen. [Explore the two drawings](ring-codes.md#what-can-pairwise-checks-miss) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/contact-code.zip)

**[How many sites does a parity rule need?](span-note.pdf)** A report fits every three-site test on a 64-site ring. Four letters together rule it out. Seven independent bits determine all 64 letters, with no extra double bonds needed. [Work through the example](ring-codes.md#an-impossible-report) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/affine-span.zip)

## How much can one distance reveal?

**[When should a measurement change the next question?](adaptive-note.pdf)** For a five-carbon ring with 16 possible shapes, choosing a second atom pair after the first reading identifies every shape. Choosing both pairs in advance yields at most 12 different answers. Use the two-page guide to follow one shape through the measurements. [Choose the second distance](https://www.graviterra.org/stereolib#sl-contact) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/atom-distances.zip)

**[What a distance says about stereochemistry](atom-distances.md)** Two models of a chain of nine rings differ at three junctions. The distance between the terminal carbons rounds to the same value at six decimal places. In a chain of thirteen rings, one exact distance distinguishes 16,777,216 shapes up to congruence. [Try rounding the measurements](https://www.graviterra.org/stereolib#sl-distance) · [PDF](atom-note.pdf) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/atom-distances.zip)

## What can you recover from a drawing?

**[What can one view of a ring determine?](all-views.md)** An ideal chair and a boat share one labelled drawing. Tilt the view to separate them, see which measurements work in every direction and explore how a branched sugar can require 38 readings or only three. [Interactive view](https://www.graviterra.org/stereolib#sl-view) · [PDF](view-note.pdf) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/all-views.zip)

**[Three methylenes and the stereochemistry of a whole ring](mix-note.pdf)** asks how much a small change in a drawing can hide. Two projections agree on every three-site reading and share no four-site configuration. [Coordinates and replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/common-parity.zip) · [Music and measurement](music-and-rings.md)

**[One drawing, 63 E/Z patterns](projected-rings.md)** shows why every five-site assignment can work while one six-site combination fails. It includes Python replays and a construction mixing R/S, E/Z and M/P.

- [One drawing, sixty-three E/Z words (PDF)](lift-note.pdf) proves a general construction for prescribed patterns and their multiplicities under depth reversal.
- [Three notes, four configurations (PDF)](orient-note.pdf) connects methyl distances to constraints on a whole mixture and gives sharp six- and eight-atom bounds in a symmetric ring family.

## When do identical measurements hide a different ring?

[Two chords that tell rings apart](music-and-rings.md) shows why the very same four-note shapes that share all six intervals can settle every remaining ambiguity in a 24-site ring test.

[When two rings have the same triangles (PDF)](fiber-note.pdf) exhibits configurations with matching indexed R/S assignments and matching inventories of element-labelled triangles. Four-carbon distances reveal the difference. The [replay package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/shape-fiber.zip) includes molecular records, a decoder and a listening example using musical intervals.

## How many configurations can share a ring shape?

**[Two shapes cover 256 configurations](ring-shapes.md)** walks through the 18-carbon example, the two assignments lost under exact staggering and the coordinate and name checks.

- [Flexible rings (PDF)](flex-note.pdf) proves a sharp maximum of 192 configurations on one backbone under explicit distance constraints. [Names and molecular records](../papers/data/ring-flex/chemistry/molecules/)
- [Diamond-lattice rings (PDF)](diamond-note.pdf) finds two eight-site obstructions that no seven-site test detects. Linked chair records can also encode an arbitrary exact-cover problem. [Enumeration](../papers/data/diamond-transport/chemistry/logic/ring18.json)

## How many signs reveal a difference?

**[Symmetry and counting](symmetry-and-counting.md)** explains how to compare several sites under the same atom correspondence. It includes examples, exact counts and replay commands for the following studies.

- [Seven sites for a mirror, eight for a pair (PDF)](intrinsic-signs-note.pdf) gives sharp bounds on products of signs under ring symmetries. [The hardest pair of branched ligands (PDF)](intrinsic-forks-note.pdf) explains an 11-site mirror test via the Thue–Morse sequence.
- [Twin branches (PDF)](twin-branches-note.pdf) connects a difference in population probabilities to the exact number of covers. [Finite actions (PDF)](finite-actions-note.pdf) shows how to discard irrelevant atom maps.
- [Marked carbon rings (PDF)](ternary-rings-note.pdf) keeps the molecular files identical and varies which frame reversals are permitted. That changes the first distinction from 12 draws to 16.
- [Carbon skeletons (PDF)](composite-rings-note.pdf) realizes binary constraints on exchanges at fixed sites. [Moving sites (PDF)](moving-sites-note.pdf) extends the counting construction to graphs on which every measured site can move.

## What can a mixture tell us?

**[Two ring populations agree on every triple. Four draws tell them apart.](ring-populations.md)** Follow a nine-site example from coordinate files to exact probabilities, then see why ten draws suffice for rational populations at every ring size.

- [How many observations must share one atom map? (PDF)](dihedral-populations-note.pdf) gives the sharp bounds of 10, 8 and 4 under rotation and reversal, with examples attaining each. [Comparison tool](../../tools/stereo_orbit_law.py)
- [Which E/Z assignments can one ring record encode? (PDF)](tetrahedral-tethers-note.pdf) shows how two models can allow exactly the same 16 assignments while only one can sample them uniformly. [Construction and replay](ring-populations.md#same-possible-words-different-probabilities)
- [Distances measured on the same molecule (PDF)](stereo-populations-note.pdf) compares mixtures with disjoint sets of configurations and asks what joint measurements recover.
- [Observations at a metal centre (PDF)](coordination-observation-note.pdf) exhibits distinct mixtures that agree on every donor pair’s trans fraction.

## When do all observations fit one structure?

- [A common realization (PDF)](common-realization-note.pdf) asks when several observations have a single molecular witness. [Lean proof](../../TetraStereo/Combinatorics/CommonRealization.lean)
- [Triene parity (PDF)](triene-observation-design-note.pdf) uses two binary choices to impose a joint condition on three double bonds. [Pose records](../papers/data/triene-observation-design/)
- [Alkene geometry from projections (PDF)](projected-alkene-note.pdf) derives which E/Z words can survive ring closure. [Symmetry and depth (PDF)](polyene-symmetry-depth-note.pdf) asks when a single record describes the entire set.
- [Shared ring junctions (PDF)](shared-junctions-note.pdf) follows a decision along two ring paths. In a related [spiro study](../../RING_STATUS.md#testing-an-encoding-against-allowed-motions), 471 records reduced to 470 sets of possible completions.
- [Partial cage records](../papers/partial-ring-stereochemistry.md) recover 621 observations from Standard InChI. [Directional SMILES](../papers/cyclic-directional-smiles.md) explains when explicit hydrogen is essential.
- [Alkene circuits](../papers/alkene-circuit-parity.md) and [networks of paired subunits](../papers/alkene-network-switching.md) track distinctions shared by several double bonds.

## Which atoms must correspond?

- [Cyclic registration (PDF)](cyclic-registration-note.pdf) gives a 48-carbon ring where every three of four features can be matched, yet no one map matches all four. [How far must a joint reading extend? (PDF)](registration-distance-note.pdf) studies the distance between the sites being compared.
- [Coupled stereogenic units (PDF)](common-frame-transport-note.pdf) follows one atom correspondence across linked metal centres. [Structure files](../../validation/ring-chronology/dinuclear-helicate-structures/README.md)
- [Mirror symmetry in branched glycans (PDF)](glycan-mirror.pdf) tests which exchanges match a sugar to its mirror. [Cyclic sugar names (PDF)](cyclic-glucan-names.pdf) accompanies the [8,256-graph naming test](../../RING_STATUS.md#cyclic-sugar-names-and-mirror-symmetry). See also [four database name collisions](../papers/glycan-name-collisions/).
- [Cubane isotope patterns (PDF)](cubane-isotope-chirality-note.pdf) shows how four groups of labels distinguish a mirror even when any three admit a match. [Coordinates and comparisons](../papers/data/cubane-isotope-chirality/)

## Which shapes can move into each other?

- [Configuration spaces](../../RING_STATUS.md#testing-an-encoding-against-allowed-motions) combine continuous motion with one permitted atom exchange. [Lean reduction](../../TetraStereo/Combinatorics/ConfigurationSpaceCells.lean)
- [Signed bends and mirror motion (PDF)](puckering-note.pdf) proves the four-sign-change criterion near a strictly convex planar ring with fixed lengths. [Exact examples](../../RING_STATUS.md#ring-bends-at-fixed-bond-lengths)
- [Six-site classification](../papers/six-vertex-subgraphs.md) covers all simple graphs on six labelled vertices in the straight-edge model. See the [unknotted chiral cage](../papers/six-vertex-cage-colours.md), [28-component certificate](../papers/six-vertex-28-certificate.md) and [seven-site limit](../papers/heptagon-motion.md).
- [Removing side chains](../papers/tetrahedral-ring-core.md) reduces motion tests with local hands. The [diether study](../papers/straight-bond-ring-configurations.md) finds 36 classes among 48 deposited structures and 46 after including reflections. [Short-ring classifier](../papers/short-ring-motion-names.md)
- [Whitehead links](../papers/alkene-whitehead-stereochemistry.md) distinguish embeddings at fixed E or fixed Z. [Betweenanenes](../papers/betweenanene-bridge-stereochemistry.md) and [isotope placements](../papers/betweenanene-isotope-patterns.md) connect the model to experimental examples.

## When can one isotope change a descriptor?

- [Two equivalent carbon sites](../papers/crosslinked-alkene-equal-arrivals.md) give opposite E/Z assignments at fixed coordinates. The report includes the placement rule for a family of cages.
- [A cycle in isotope priority (PDF)](isotope-priority-note.pdf) traces a software disagreement across 24 equivalent SMILES. [Reproduction](../../RING_STATUS.md#when-isotope-comparisons-give-a-cycle)
- [Isotope placement in carbon cages (PDF)](isotope-cage-note.pdf) derives the prism comparison. It cites a companion draft for background. [Pentaprismane (PDF)](prism-mass-note.pdf) isolates a single substitution, and [carbon and hydrogen together (PDF)](joint-isotope-note.pdf) shows what adding deuterium changes.
- [Isotope transfer at Rule 4a (PDF)](late-isotope-note.pdf) examines why different implementations disagree at a later stage of the comparison.

## How are the two ends of a double bond ranked?

- [Fresh comparisons at both ends (PDF)](first-return-correction-note.pdf) explains why the root matters. [Octylcyclooctene example](../papers/octylcyclooctene-root-assignment.md)
- [Equivalent alkene sites (PDF)](alkene-orbit-note.pdf) tests whether assignments respect atom exchanges. [Programmed ring priorities (PDF)](programmable-ring-priorities-note.pdf) uses symmetry to check reported E/Z patterns.
- [An unmarked fork (PDF)](unmarked-fork-note.pdf), [three children (PDF)](three-child-rule4a-note.pdf) and [identical child labels (PDF)](tied-child-rule4a-note.pdf) isolate how recursive auxiliary comparisons affect the final descriptor. [Molecular replays](../../RING_STATUS.md#when-six-child-descriptors-give-opposite-alkene-assignments)

For the remaining chemical questions, see [the evaluator’s domain and open obligations](../../RING_STATUS.md#domain-and-remaining-work). The geometric examples and synthetic populations do not establish experimental stability or universal IUPAC correctness.
