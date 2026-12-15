# V · Reconstruction, precision and choosing what to observe

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## V01

### A noncycle with complete two-site projections

**Catalogue claim**

A second positive equation gives all 64 even seven-site words uniquely up to reversal. Every assignment of the four signs on any two sites extends. The first equation fails this at two pairs, proving inequivalence under switching and site permutation. The two positive-weight versions and a cycle have the same output table on three ideal 84-carbon drawings.

Evidence in snapshot · Lean component + Finite evidence

[columns-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/columns-note.pdf) · [ContactSevenSecond.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSevenSecond.lean)

**Assessment** Specific construction.

[Lawrence et al., survey of covering arrays](https://csrc.nist.gov/pubs/journal/2011/04/a-survey-of-binary-covering-arrays/final) and [sections of a cube](https://arxiv.org/abs/1810.02729)

Each site is a four-symbol variable. Strength two means every ordered pair occurs at least once. The extra feature is that the entire zero set of one real equation has this property while projecting exactly twice onto all even lamp words. Direct enumeration gives all 16 outcomes on all 21 site pairs in B. In A two pairs have only 14. This is also evidence for S13. The 84-carbon interpretations require a separate geometry check.

**Next test**

Search covering arrays constrained to a hyperplane with a specified binary quotient. Count the example only once across S and V.

## V02

### Four witnesses, five adaptive questions, six fixed sites

**Catalogue claim**

For the union of signed A and positive B on fixed slots, a question reads both ordered signs at one site. The shortest certificates use three sites for 84 rows and four for 172. Choosing sites adaptively needs five in the worst case. A fixed list needs six. Knowing the model in advance takes four in the worst case.

Evidence in snapshot · Finite evidence

[columns-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/columns-note.pdf) · [probe-placement.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/probe-placement.md)

**Assessment** Specific separation.

[Buhrman–de Wolf, §2](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf) and [Test Cover](https://arxiv.org/abs/1204.4368)

Certificates, decision trees and separating families are established notions. Here the target is the entire signed row, a query has four possible answers and there are two possible equations on the same slots. This yields a concrete 4, 5, 6 separation. The certificates can be shorter because the person demonstrating a row knows it in advance.

**Next test**

Reproduced all certificate counts and depths, including four fixed probes when the equation is known. Search for the same separation on unions of two affine sections.

## V03

### One flexible reading saves six

**Catalogue claim**

For two possible 32-site drawings, 16 fixed sites are necessary and sufficient. Nine fixed answers can choose the tenth reading to finish. A different drawing has a decisive eight-site window while another 21-site window fails.

Evidence in snapshot · Written argument + Finite evidence

[last-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/last-note.pdf) · [window-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/window-note.pdf)

**Assessment** Instance and design question.

[Test Cover](https://arxiv.org/abs/1212.0117) and [decision-tree measures](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf)

Information sets give an immediate comparison for one linear code. A union can require cross-code separations as well, and a contiguous window restricts the allowable subsets. The 16-fixed versus 9-plus-1 separation and the failures of long windows concern particular sets of words. The two examples use different drawings.

**Next test**

Extract the two code descriptions and prove the fixed lower bound by a hitting-set certificate. Look for a parametric gap under a single adaptive query.

## V04

### Seeing fewer letters to recover more depth

**Catalogue claim**

Six E/Z readings and two comparisons distinguish all 161 normalized depth states of one eight-site drawing. Even a full eight-letter report can leave three. Eight binary questions are optimal by counting.

Evidence in snapshot · Finite evidence

[readings-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/readings-note.pdf)

**Assessment** Finite optimal design.

[Parity queries, Definition 3.1.1](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-39.pdf#page=25)

There is a universal counting bound of eight binary answers for 161 states. Its attainment using only six specified site letters and two first-arm comparisons is the interesting finite result. The target retains the depth information even when the full letter word is ambiguous. It is a richer observable model than recovery of an E/Z word.

**Next test**

All 161 distinct projections reproduced. Enumerate optimal allowed tests up to symmetries of the drawing. Generalize to a restricted-query embedding problem.

## V05

### An exact graph threshold for every viewing direction

**Missing hypothesis in snapshot.** The exceptional-axis formula assumes a connected, noncomplete measurement graph with 1 ≤ κ ≤ d.

**Catalogue claim**

For a generic placement of N ≥ d+2 points, recovery from every registered projection and specified distances is equivalent to (d+1)-vertex connectivity of the measurement graph. For connectivity κ ≤ d the exceptional axes have dimension d−κ.

Evidence in snapshot · Lean component + Written argument

[view-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/view-note.pdf)

**Assessment** High-priority characterization.

[Connelly, Gortler and Theran, introduction](https://link.springer.com/article/10.1007/s00493-024-00119-x) and [Balan, Casazza and Edidin, §2](https://math.umd.edu/~rvbalan/PAPERS/MyPapers/AbsValFrame_ACHAarticle.pdf)

Ordinary line rigidity uses generic depths. Here one generic ambient placement must work for every projection axis, including exceptional depths. One depth vector is in the placement subspace, while a competing lift can be outside it. The sum-and-difference split is classical phase retrieval. The candidate advance is identifying the split ranks with vertex connectivity and computing the exceptional projective dimension d−κ for connected noncomplete graphs with κ ≤ d. Check the all-graphs quantifier separately.

**Next test**

Search phase retrieval with signals in a prescribed subspace against unrestricted competitors and matroid connectivity. Verify the codimension calculation even for a cut isolating one vertex. Treat disconnected graphs separately.

## V06

### Two centroid distances handle all views

**Catalogue claim**

For a fixed connected placement, at most two carefully weighted centroid distances distinguish every compatible realization across viewing directions modulo depth shift and reflection. The sugar case separates fixed and view-dependent lists.

Evidence in snapshot · Written argument + Finite evidence

[view-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/view-note.pdf)

**Assessment** Geometric bound candidate.

[Real phase retrieval, §2](https://math.umd.edu/~rvbalan/PAPERS/MyPapers/AbsValFrame_ACHAarticle.pdf) and [algebraic injectivity](https://www.sciencedirect.com/science/article/pii/S1063520314000876)

Two additional distances do not recover a general signal. The base data include a registered image, bond lengths and all incident angles in a connected three-dimensional placement. The weights may depend on that placement and must then work in every view. The proposed reduction of all ambiguities to finitely many maps on planes and the sharp example are the points to audit. The precision bounds in Theorem 2 concern a different generic placement question.

**Next test**

Check degeneracies and vanishing projections, conversion of signed functionals to centroids and whether the lower example allows adaptive weights.

## V07

### Exactly which products of hands survive?

**Catalogue claim**

Under generic common-view comparison a product is invariant exactly when each sign block contributes evenly. Sequences of partial reflections realize independent block flips. Link topology gives exact distance counts for trees and cycles.

Evidence in snapshot · Lean component + Written argument

[atom-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/atom-note.pdf)

**Assessment** Rigidity extension candidate.

[Garamvölgyi and Jordán on partial reflections](https://epubs.siam.org/doi/10.1137/23M157065X)

Partial reflection across a separator and globally linked pairs are established. Once all block flips are available, the invariant monomials are exactly those with even multiplicity in each block by elementary binary duality. The substantive problem is the characterization of blocks for the common-view data and realization of the independent flips in a sequence. The viewing direction can change between steps.

**Next test**

Match the exact separation hypotheses with the linked-pair theorem. Audit the cut counts for trees and cycles without treating a sequence as one camera image.

## V08

### One chord can read a path of reflections

**Catalogue claim**

In a generic tree of pieces a distance reads the choices on the path between occurrence subtrees. At bounded diameter, one spiro-chain distance can have optimal minimum gaps of order 4⁻ᵐ for shapes and 2⁻ᵐ for relative junction words.

Evidence in snapshot · Written argument + Finite evidence

[atom-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/atom-note.pdf)

**Assessment** Quantitative construction candidate.

[Partial reflections and linked pairs](https://epubs.siam.org/doi/10.1137/23M157065X)

Tree separators explain which reflections can affect a distance. Distinguishing all different choices on the path using a single distance needs injectivity on that path. Packing bounded distances yields the upper bounds on the smallest gap. The project claims simultaneous attainment of the 4⁻ᵐ and 2⁻ᵐ scales with strict local geometry. These are separate lower bounds for two targets.

**Next test**

Check the constants at the narrowest pair and that perturbations preserving strictness and genericity keep both scales. Search discretizable distance geometry and single-distance pruning.

## V09

### When adapting is worth paying for

**Catalogue claim**

Under the finite full-support and sufficiency assumptions, a state certificate insufficient globally characterizes possible strict expected savings for some positive prices. In an ordered 27-site chain four adaptive versus 14 fixed distances are sharp.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[atom-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/atom-note.pdf) · [adaptive-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/adaptive-note.pdf) · [atom-distances.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/atom-distances.md)

**Assessment** Elementary criterion and examples.

[Buhrman–de Wolf, §2](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf) and [decision trees for identification](https://www.sciencedirect.com/science/article/pii/S0304397524005139)

Every successful path certifies the target for its state. If a local certificate fails elsewhere, price its tests together below that state’s positive probability, price other tests at one and use a fixed optimum on failure. This proves the existential price advantage directly. It gives no advantage guarantee for a preset schedule. The sharp chain and contact-filtered cyclopentane examples concern different menus.

**Next test**

Compare with optimal decision-tree results on variable prices. Verify four versus fourteen independently of the two-step cyclopentane calculation.

## V10

### Local contacts, global observability

**Catalogue claim**

In the pairwise binary constraint model the majority and affine-hull results characterize sufficient fixed observations and the parity equations shared by all survivors.

Evidence in snapshot · Lean component

[ContactMajority.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactMajority.lean) · [ContactHull.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactHull.lean) · [atom-distances.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/atom-distances.md)

**Assessment** Classical characterization and consequence.

[Bodirsky and Pinsker, discussion of Boolean bijunctivity](https://dmg.tuwien.ac.at/pinsker/papers/schaefer/schaefer_bodpin.pdf#page=40) and [2-SAT components](https://ti.inf.ethz.ch/ew/courses/SAT15/sat.pdf#page=100)

Majority closure characterizes relations definable by 2-CNF. To see the rest, for a varying class choose satisfying rows on opposite sides with the fewest differing positions. Take the majority of those rows with any third solution. On differing positions the majority follows that solution. Minimality forces it to reproduce one endpoint on all of them. Thus all differing positions are in that class. Such a pair exists for each class, proving the observation and affine-hull criteria.

**Next test**

Search the same argument under median algebras and halfspace coordinates. Credit the Lean formalization separately from the elementary implication.

## V11

### Independent disorder and the support of a joint record

**Catalogue claim**

Two binary tethers realize triene parity. Three-state assemblies can realize a particular 16-word support impossible with binary groups in the stated model. The least word mass is at most 1/27 with at most three settings, versus uniform 1/16 with four.

Evidence in snapshot · Written argument + Finite evidence

[triene-observation-design-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/triene-observation-design-note.pdf) · [tetrahedral-tethers-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/tetrahedral-tethers-note.pdf)

**Assessment** Restricted support candidate.

[IUCr dictionary, disorder assemblies and groups](https://www.iucr.org/__data/assets/pdf_file/0012/80202/cif.dic.xrodic.pdf#page=181) and [binary constraint classes](https://people.csail.mit.edu/madhu/papers/2001/kstw.pdf#page=12)

The data vocabulary permits local alternatives. The mathematical problem imposes a product law and two flanking inputs to each comparison. Two binary choices generating the triene parity word is elementary. The nine-site minimum for a specified separation from binary groups and the 1/27 bound for three settings need additional support and probability arguments. The file vocabulary alone gives neither.

**Next test**

Compare with independent-source networks and sumsets of small supports. Test whether unequal probabilities, empty settings or duplicated outputs alter the claimed extremum.

## V12

### Symmetry expands one written collection

**Catalogue claim**

For the symmetric five-site polyene, four indexed choices cover all 16 even words modulo allowed maps. A mark removes that expansion. For four sites one collection can give all odd words but at most six of the eight even words.

Evidence in snapshot · Written argument + Finite evidence

[polyene-symmetry-depth-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/polyene-symmetry-depth-note.pdf) · [common-realization-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/common-realization-note.pdf)

**Assessment** Constrained covering candidate.

[Cyclically covering subspaces](https://www.sciencedirect.com/science/article/pii/S0097316521000352) and [RDKit enhanced stereo model](https://rdkit.org/docs/RDKit_Book.html#support-for-enhanced-stereochemistry)

Cyclic shifts covering a binary space already form a mathematical problem. Here the target is a parity coset, the starting affine set has disjoint inversion groups, and reflected words can also be used. These restrictions matter for the five-site success and four-site obstruction. The group action on transported letters is part of the model. Software support for a particular bond encoding is a separate issue.

**Next test**

Classify disjoint-support affine covers under cyclic and dihedral action separately. Repeat with a marked site to see exactly which orbit expansion is lost.

## V13

### Records as sets of possible completions

**Catalogue claim**

Joint constraints on the same realization can disagree even when sitewise marginals agree. One five-ring example has 471 constraint records and 470 distinct completion sets over 3,131 tested assignments.

Evidence in snapshot · Written argument + Finite evidence

[shared-junctions-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/shared-junctions-note.pdf) · [common-realization-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/common-realization-note.pdf) · [registration-and-ring-names.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/registration-and-ring-names.md)

**Assessment** Established semantics and application.

[Libkin, How to Define Certain Answers](https://www.ijcai.org/Proceedings/15/Papers/609.pdf#page=1)

An incomplete record denoting a set of possible worlds, and distinct descriptions denoting the same set, are established ideas. Intersecting constraints before projection enforces a common witness. Separate projections can use different witnesses. The five-ring 471-to-470 example is a concrete test of stereochemical registration and quotienting, with no general novelty claim for the semantics.

**Next test**

Reproduce the two equal completion sets using canonical orbit representatives. Check equalities on the same registered backbone before and after allowing automorphisms.

## V14

### Two sites after seeing the report, all seven before

**Catalogue claim**

Each of two systems realizes each even lamp pattern in two opposite rows. Seeing the lamps first lets you choose two sites to recover the system and the entire signed row. If the locations must be fixed in advance, one explicit relative switch of the two equations forces all seven, even though the same lamp pattern is available for decoding. Each site has a witness pair agreeing everywhere else.

Evidence in snapshot · Written argument + Finite evidence

[probe-placement.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/probe-placement.md) · [columns-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/columns-note.pdf)

**Assessment** Extremal example.

[Test Cover](https://arxiv.org/abs/1204.4368) and [certificate and decision-tree comparison](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf)

Both decoders receive the lamp pattern. After seeing it, one site from each agreement colour distinguishes the two equations, and a first sign fixes direction. A fixed set must hit both colour classes for every pattern. Needing every site is equivalent to having each singleton among those classes. The explicit two disjoint real sections realizing this extreme are the contribution to compare. V02 has no lamp side information.

**Next test**

Replayed all 64 switches. There were 41 overlaps, 13 minima of five, nine of six and one of seven. Search zero-error coding with side information available at query selection.
