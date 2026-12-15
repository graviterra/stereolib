# H · Chemical graph comparisons and formal algorithms

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

The [Blue Book, P-9](https://iupac.qmul.ac.uk/BlueBook/P9.html) sets out recommendations. [Hanson et al. (2018)](https://doi.org/10.1021/acs.jcim.8b00324) propose revisions to Rules 1b and 2 and an additional Rule 6. Software observations are indexed by implementation and release. A result about a particular comparator, including a proof that two implementations differ, cannot by itself settle which interpretation a nomenclature authority intended.

## H01

### An isotope selects a pairing by an interval

**Catalogue claim**

In the four-arc cage family a label t bonds along a long arc of length u selects its endpoints exactly when abs(2t−u) < v for short length v. Equality selects the short pairing. Odd u and v=1 need two labels for the long pairing.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[crosslinked-alkene-equal-arrivals.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/crosslinked-alkene-equal-arrivals.md) · [crosslinked-alkene-single-isotope.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/crosslinked-alkene-single-isotope.md) · [shared-isotope-paths.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/shared-isotope-paths.md)

**Assessment** Candidate molecular reduction and sharp label count.

[Diastereotopy](https://goldbook.iupac.org/terms/view/D01685) already uses replacement leading to diastereomers. [The four-arc cage](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/crosslinked-alkene-equal-arrivals.md) has a specific quantitative question. Exterior arcs have lengths u>v, paired tails at either end have equal positive lengths and there is one exterior ¹³C. The long arc selects both its own endpoints precisely for |2t−u|<v. At equality the same isotope is reached in one sphere by two paths. The shorter direction reaches a junction presenting C,C,H before the other leaves a C,H,H methylene. [Rule 1a then Rule 2](https://iupac.qmul.ac.uk/BlueBook/P9.html#9203) explain why tied distances are insufficient. For v=1 and odd u no interior integer works, and two immediate attachment marks suffice. The equal-width example with equivalent carbon sites is a separate symmetry case. The interval arithmetic is formalized, while the general molecular ordering is a written argument. Compare substitution studies on four-path cages for a matching tie-boundary and sharp minimum.

**Next test**

Compare substitution studies on four-path cages for a matching tie-boundary and sharp minimum.

## H02

### Isotopic geometry when both ends tie

**Catalogue claim**

Balanced cages can turn an enantiomer pair into diastereomers while both ends tie. The betweenanene extension identifies which isotope patterns change the readout on a fixed bridge arrangement.

Evidence in snapshot · Written argument + Finite evidence

[balanced-cage-isotope-pairing.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/balanced-cage-isotope-pairing.md) · [betweenanene-isotope-patterns.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/betweenanene-isotope-patterns.md)

**Assessment** Established experimental precedent with a candidate isotope extension.

[Marshall and Lewellyn, footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) isolated 13c and 13t and identified the equal-bridge naming problem. The [bridge isotope test](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/betweenanene-isotope-patterns.md) uses the first and last unequal positions of two binary isotope words. If these favour different paths, the readout flips at one end. Equality preserves a path exchange.

In the separate [balanced cage](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/balanced-cage-isotope-pairing.md), marking opposite paths at matched positions retains a joint exchange. It ties both endpoint comparisons while making the correspondence between attachments informative. The reported enantiomer-to-diastereomer change requires comparing the full configured graph with its mirror under one common admissible map. Check isotopomer studies with coupled path exchanges, keeping the original geometry fixed.

Additional reference · [Blue Book P-92.3](https://iupac.qmul.ac.uk/BlueBook/P9.html#9203)

**Next test**

Check isotopomer studies with coupled path exchanges, keeping the original geometry fixed.

## H03

### Prism and cage priority algorithms

**Catalogue claim**

Two isotope words determine every site on ideal outward-H prisms in linear time. Joint carbon and hydrogen rankings can reverse one descriptor. Dodecahedrane tests the role of a shared map across paths.

Evidence in snapshot · Written argument + Finite evidence

[isotope-cage-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/isotope-cage-note.pdf) · [joint-isotope-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-isotope-note.pdf) · [prism-mass-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/prism-mass-note.pdf)

**Assessment** Established string algorithm with a candidate chemical reduction.

[Manacher's linear palindrome search](https://doi.org/10.1145/321892.321896) already gives the algorithmic foundation. Tripling a cyclic word and examining middle-copy odd palindrome radii locates its first left-right mismatch at each site. [The prism proof](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/isotope-cage-note.pdf) must first show that the constitutionally ranked paths deliver precisely those offsets, including layer changes, reflections and the exceptional cube. It assumes ideal outward-H configurations. A bit per carbon is sufficient only for the binary isotope setting. [Joint carbon and hydrogen](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-isotope-note.pdf) and [variable carbon masses](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/prism-mass-note.pdf) require their own comparisons. On pentaprismane either one selected deuteration or a specified ¹³C→¹⁴C change reverses one reading in the reported controls.

Dodecahedrane also requires a shared admissible atom map. One mark leaves twelve sites strict through Rule 2, eighteen determined through Rule 5. Two appropriately separated marks make all twenty strict. Full strictness with achirality requires eight in the model. These are isotope-placement statements about an existing skeleton. Compare isotope-decorated prism and dodecahedral orbit enumerations that also test actual ligand priority.

Additional reference · [Hanson et al., Fig. 7](https://doi.org/10.1021/acs.jcim.8b00324)

**Next test**

Compare isotope-decorated prism and dodecahedral orbit enumerations that also test actual ligand priority.

## H04

### Early isotope decisions require remote context

**Catalogue claim**

A sphere-two mass comparison can require unbounded constitutional lookahead. One methyl or methylene change can switch distant outputs or the entire ring’s assignments. A remote branch can select the donor that matters.

Evidence in snapshot · Written argument + Finite evidence

[isotope-parent-horizon.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/isotope-parent-horizon.md) · [antipodal-pendant-crossover.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/antipodal-pendant-crossover.md) · [halocycloalkane-priority.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/halocycloalkane-priority.md) · [addressed-ring-donors.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/addressed-ring-donors.md)

**Assessment** Candidate locality lower bound.

[The ranking hierarchy](https://iupac.qmul.ac.uk/BlueBook/P9.html#920105) and [reference descriptor comparisons](https://doi.org/10.1016/j.tetasy.2005.05.037) have clear antecedents. In the [two long return paths](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/isotope-parent-horizon.md), the ¹³C comparison occurs at sphere two but ordering its sibling branches first requires a constitutional difference at sphere n+3 from the focus. Its location follows from which arrival has become a terminal duplicate. This separates the location of the decisive mass from the depth needed to interpret it.

Other examples are distinct. [One halogen replacement](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/halocycloalkane-priority.md) can reverse an entire array. [Adding CH₂](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/antipodal-pendant-crossover.md) shifts an exocyclic comparison. [Bromination position](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/addressed-ring-donors.md) selects a donor. These interventions alter constitution. Check earlier examples with constant deciding depth, unbounded preliminary ranking depth and equal prior-rule results.

**Next test**

Check earlier examples with constant deciding depth, unbounded preliminary ranking depth and equal prior-rule results.

## H05

### A cycle in priority is a tournament problem

**Catalogue claim**

Four-way ranking with strict antisymmetric but nontransitive comparisons makes output depend on ordering. A fixed tetrahedron gives a 12-to-12 split across 24 equivalent serializations under the specified labeller.

Evidence in snapshot · Lean component + Finite evidence

[isotope-priority-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/isotope-priority-note.pdf) · [TetrahedralPriorityTournament.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/TetrahedralPriorityTournament.lean)

**Assessment** Versioned software witness and an elementary finite sorting theorem.

[Rédei's theorem](https://oc.g-scop.grenoble-inp.fr/conf/sgt2013/oleron.pdf#page=17) supplies Hamilton paths in tournaments. It does not give the parity distribution over insertion orders. [The cited program](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/isotope-priority-note.pdf) can tie an unlabelled carbon and an unlabelled duplicate while placing an explicit isotope strictly between their physical masses. Compare [Hanson's stated zero-mass proposal](https://doi.org/10.1021/acs.jcim.8b00324). This is evidence about stock CDK/Centres 1.0.

We independently oriented the six unordered pairs in all 64 ways. For each of 24 starting permutations we inserted each new vertex ahead of the terminal run it beats, then counted final orders and inversion parity. Sorted outdegrees 0123 give one output. The types 0222 and 1113 each give three outputs, all of one parity. Only 1122 gives five outputs with a 12–12 split. The four types have 24,8,8,24 labelled tournaments respectively. Molecular realization and the reported all-S result in RDKit 2025.09.6 are separate checks. The finite theorem needs fixed antisymmetric strict signs and that sorter. Look for parity-weighted tournament insertion results and rerun the molecule on independent scalar-mass implementations.

**Next test**

Look for parity-weighted tournament insertion results and rerun the molecule on independent scalar-mass implementations.

## H06

### Equivariance as a test of assignment

**Catalogue claim**

Symmetry-related alkene sites can receive different letters after canonical round trips. Five independently adjustable constitutional controls generate all 32 output words while retaining the designated geometries.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[alkene-orbit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/alkene-orbit-note.pdf) · [programmable-ring-priorities-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/programmable-ring-priorities-note.pdf) · [EquivariantWinners.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/EquivariantWinners.lean)

**Assessment** Standard equivariant-map principle with candidate software families.

[The equivariant-map bijection](https://www.uni-math.gwdg.de/tammo/d01.pdf#page=12) identifies a map from G/H with a value fixed by H. A descriptor with trivial action must be constant on each admissible orbit. A unique carrier choice requires a fixed carrier. The orbit edit distance to constancy is simply orbit size minus the largest letter multiplicity.

[Equivalent sites](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/alkene-orbit-note.pdf) in a 23-carbon dimer read E and Z after the specified canonical round trip on RDKit 2025.09.6 and 2026.09.3. The [five-unit family](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/programmable-ring-priorities-note.pdf) holds the relevant short-bridge geometries fixed and varies methyl positions in 32 constitutions. The symmetry-based strict prescription gives ZZZZZ throughout, while all 32 software words occur. This is stronger than one mismatched label and differs from permuting a single graph. Compare other implementations on the same preserved frames, including permutations of the two endpoints.

Additional reference · [Blue Book P-92.4](https://iupac.qmul.ac.uk/BlueBook/P9.html#9204)

**Next test**

Compare other implementations on the same preserved frames, including permutations of the two endpoints.

## H07

### Fresh roots, repeated returns and transfer

**Catalogue claim**

Rebuilding both comparisons can change either or both priorities. The saturated transfer transports the two fresh comparisons. Additional cycle conditions delimit a polycyclic extension. Duplicate origins alone can separate polycyclic ligands.

Evidence in snapshot · Lean component + Written argument

[first-return-correction-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/first-return-correction-note.pdf) · [alkene-end-root-sources.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-end-root-sources.md) · [alkene-tetrahedral-transfer.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-tetrahedral-transfer.md) · [double-ended-alkene-return.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/double-ended-alkene-return.md) · [polycyclic-alkene-transfer.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/polycyclic-alkene-transfer.md) · [polycyclic-alkene-rule1b.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/polycyclic-alkene-rule1b.md) · [octylcyclooctene-root-assignment.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/octylcyclooctene-root-assignment.md)

**Assessment** Candidate comparison transfer under a specified convention.

We inspected [Custer p. 8](https://match.pmf.kg.ac.rs/electronic_versions/Match21/match21_3-31.pdf#page=6) on construction at a designated endpoint and [p. 12](https://match.pmf.kg.ac.rs/electronic_versions/Match21/match21_3-31.pdf#page=10) on redirecting a tree for subsidiary descriptors. [Blue Book P-93.5.1.4.2.2, Example 4](https://iupac.qmul.ac.uk/BlueBook/P9.html#930501040202) compares arms on both sides of an alkene between distinct rings. Neither example distinguishes histories in which an exterior path reaches the other endpoint. [The note](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/first-return-correction-note.pdf) identifies a reused history with pruning after the first encounters of the partner. A sphere sum over disjoint removed subtrees is ordinary counting.

The [monocycle transfer](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-tetrahedral-transfer.md) preserves the original exterior pair rankings and first differing spheres after adding a methyl at each saturated endpoint, conditional on fresh roots. The [polycyclic sufficient condition](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/polycyclic-alkene-transfer.md) retains one ordinary tree comparison arm. A [separate family](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/polycyclic-alkene-rule1b.md) ties through Rule 1a and separates on duplicate origins. No unique tetrahedral letter on the saturated analogue is required. Find an authoritative worked primary E/Z example where an exterior return precedes the decisive sphere.

**Next test**

Find an authoritative worked primary E/Z example where an exterior return precedes the decisive sphere.

## H08

### When a fork overturns a priority

**Catalogue claim**

Constitutionally ordered children with identical auxiliary labels can give opposite results. Parent ranks and order inheritance matter even with three children in two Rule 4a classes or no isotope mark.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[tied-child-rule4a-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/tied-child-rule4a-note.pdf) · [three-child-rule4a-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/three-child-rule4a-note.pdf) · [unmarked-fork-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unmarked-fork-note.pdf) · [late-isotope-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/late-isotope-note.pdf) · [EndpointRankSeparation.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/EndpointRankSeparation.lean)

**Assessment** Direct prior score theorem and candidate molecular discriminators.

[Bouyssou and Doignon, Propositions 1–2](https://www.lamsade.dauphine.fr/~bouyssou/Bouyssou_Doignon_chain_bo.pdf#page=7) give the Ferrers or biorder criterion and strict score representation. On a finite domain ranks make the scores integral. Nested winning sets are therefore a direct antecedent. The [4,495-case study](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/tied-child-rule4a-note.pdf) applies that criterion to its finite tables and checks corresponding software outcomes. Equal child letters can hide a difference in the parent's own stereogenic class.

[Three children](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/three-child-rule4a-note.pdf) already allow 011 versus 100 in constitutional order. Sorting by class favours the first row and retaining parent order favours the second. [The isotope-free 81-case study](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unmarked-fork-note.pdf) reports six conflicts. [Late isotope transfer](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/late-isotope-note.pdf) changes the observed policy sensitivity after an earlier tie. [P-92.1.6(d) and P-92.5.1](https://iupac.qmul.ac.uk/BlueBook/P9.html#920106) and [Hanson's Rule 4a](https://doi.org/10.1021/acs.jcim.8b00324) motivate distinguishing the child orders. Matching letters alone does not identify an implementation's internal order. Compare first differing internal ranks, beyond endpoint letters, on independently sourced Rule 4a examples.

**Next test**

Compare first differing internal ranks, beyond endpoint letters, on independently sourced Rule 4a examples.

## H09

### Activation inside nested branches

**Catalogue claim**

Inverting one hand can activate a chain of comparisons. Higher forks separate rooted mirror symmetry from descriptor case. Twin chains and stereogenic pendants give distinct realizations of these mechanisms.

Evidence in snapshot · Written argument + Finite evidence

[nested-fork-activation.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/nested-fork-activation.md) · [fork-class-priority.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/fork-class-priority.md) · [twin-fork-order.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/twin-fork-order.md) · [stereogenic-side-chain-priority.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/stereogenic-side-chain-priority.md) · [SingleLeafForkActivation.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/SingleLeafForkActivation.lean)

**Assessment** Candidate quantitative bound and corrected software witness.

[Robinson et al.](https://doi.org/10.1016/0040-4020(76)80049-X) and [Fujita](https://doi.org/10.1246/bcsj.81.193) provide stereochemical tree enumeration precedents. [The activation bound](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/nested-fork-activation.md) adds a one-edit condition. Distinguishing two previously identical singly attached subtrees at h successive newly activated centres requires at least 2ʰ eligible sites. That doubling argument applies to this cut mechanism.

Use the [corrected case](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/fork-class-priority.md). Distinct nonmirror daughters 00011000 and 00100100 at the higher fork can still give lowercase r. The two r forks yield E, exchanging them gives Z. The stored refusal has been resolved. The acyclic F-capped series reports 48 extra ordered nonmirror lowercase pairs at sixteen total terminals. Shared software ancestry and unpublished controls warrant an independent derivation. Check the sharp site bound in prior rooted-tree activation problems and adjudicate the fork classes independently.

**Next test**

Check the sharp site bound in prior rooted-tree activation problems and adjudicate the fork classes independently.

## H10

### Kekulé independence and copy identity

**Catalogue claim**

On admitted perfectly matched components, feasible-partner means make the prepared graph invariant to allowed changes of drawing. A separate theorem characterizes recovery of copy flags from ancestor labels and gives an unbounded obstruction.

Evidence in snapshot · Lean component

[RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#constitutional-priorities-across-alternative-ring-drawings)

**Assessment** Established chemical objective with scoped formal invariance.

[P-92.1.4.4](https://iupac.qmul.ac.uk/BlueBook/P9.html#92010404) already prescribes averaging over possible positions for mancude heterocycles. [Hanson et al., Figs. 3, 6 and 7](https://doi.org/10.1021/acs.jcim.8b00324) discuss alternative drawings, attachments and isotope handling. The [optional reader](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#constitutional-priorities-across-alternative-ring-drawings) takes feasible-partner means over perfectly matched components. Both drawings must pass admission with the same connectivity, indices, record order and incident double-bond counts. Equality of the prepared graph then transports every downstream observation. Unmatched sites lie outside the result.

[Copy recovery](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingRationalLeaves.lean) is factorization of the flag through an observed ancestor word. The charged ether obstruction gives chemical content to the elementary fact that a single word cannot determine two flags. Compare feasible-position versus matching-multiplicity weighting on fused heterocycles and distinguish unmatched components.

**Next test**

Compare feasible-position versus matching-multiplicity weighting on fused heterocycles and distinguish unmatched components.

## H11

### When does the priority policy matter?

**Catalogue claim**

Valence recovers real versus duplicate status on a specified domain. For retained trees an exact decision tree lists shared-policy outcomes, and a finite extension test characterizes global transitivity on two infinite distance orders.

Evidence in snapshot · Lean component

[RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#which-ambiguity-can-affect-a-constitutional-result)

**Assessment** Candidate policy-independence theorem and a constructive two-chain test.

[Order extension](https://personal.rhul.ac.uk/uhte/035/Order.extension.pdf#page=1) applies once consistency has been shown. [The two-chain criterion](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingTransitivePolicy.lean#L250) constructs explicit positions extending a finite transcript, admits cross-chain ties and proves that two recorded answers suffice to witness failure. Both chains must keep their prescribed internal order. The [shared-policy search](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#which-ambiguity-can-affect-a-constitutional-result) reuses one answer at all occurrences. Independent per-site choices could admit a spurious joint result.

On the admitted nonmancude valence domain, addressed atomic labels and child presence recover real versus duplicate type. Full-key independence then concerns this mixed precedence only, keeping distance and fallback rules fixed. Search interleavings of two chains with cross ties and pairwise consistency before attributing originality.

Additional reference · [Blue Book P-92.2](https://iupac.qmul.ac.uk/BlueBook/P9.html#9202)

**Next test**

Search interleavings of two chains with cross ties and pairwise consistency before attributing originality.

## H12

### Path reversal and arbitrary-order interactions

**Catalogue claim**

A bridge characterizes unique neighboring occurrences under path reversal. In a separate cumulene family the descriptor changes exactly on suppressing every interior duplicate pair. A Boolean expansion reconstructs the result at all orders.

Evidence in snapshot · Lean component

[RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#coupled-oxime-readings-and-reconstructed-roots) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#cumulene-interactions-at-every-positive-order)

**Assessment** Standard combinatorial identities with a candidate molecular family.

The bridge criterion is the unique-path property of an edge. [Path reversal](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#coupled-oxime-readings-and-reconstructed-roots) can carry an occurrence without preserving an entire comparison key. The oxime profile result still takes the four relevant ray orders as hypotheses. [Binary Möbius inversion, Theorem 1.3](https://who.paris.inria.fr/Anne.Canteaut/poly.pdf#page=8) reconstructs a Boolean function from its multilinear coefficients.

In [the cumulene family](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#cumulene-interactions-at-every-positive-order) the switch is the product of all k suppression bits for k positive. Retaining any interior duplicate pair gives seqTrans for odd k and m for even k. Suppressing all gives seqCis or p respectively. The substantive question is realizing that high-order switch through graph, donor, ranking and geometry rules on the stated family. Look for prior cumulene comparison families with an all-sites interaction under the same duplicate convention.

Additional reference · [Blue Book P-92.1.4](https://iupac.qmul.ac.uk/BlueBook/P9.html#920104)

**Next test**

Look for prior cumulene comparison families with an all-sites interaction under the same duplicate convention.

## H13

### From eligible promotions to report membership

**Catalogue claim**

Pairing parity gives exact two-pair casing and consensus in the specified regenerated evaluator. Other results give cancellation for immediate-slot-only changes and localize policy disagreements. Strict constitutional roots ignore auxiliary differences.

Evidence in snapshot · Lean component

[RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#established-connections) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#full-path-graph-derivation-and-recursive-report)

**Assessment** Classical action with a profile-specific formal bridge.

[The S₄ action on pairings](https://maths.qmul.ac.uk/~pjc/MTHM024/gtrev.pdf#page=14) maps onto S₃ with Klein four kernel. Each transposition fixes one pairing and reverses two, proving equality of signs by generation. [Hanson et al.'s Rule 6](https://doi.org/10.1021/acs.jcim.8b00324) addresses promotion and cancellation. The optional regeneration extension is discussed separately after fig. 13.

The [profile-specific results](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#established-connections) connect actual prepared source comparisons, selected promotions and a unique recursive solution to final membership. For the named two-pair consensus, an odd change between representatives on either geometry blocks agreement. After success, an odd priority permutation on reflection compensates for geometric reversal. Immediate-slot-only cancellation, strict constitutional independence and propagation through recomputed descendants have different hypotheses. Distinguish consensus from a vote rule cancelling opposite pairs. Audit each promotion history against a sourced recursive rule before any chemical generalization.

**Next test**

Audit each promotion history against a sourced recursive rule before any chemical generalization.

## H14

### Witnesses against representation independence

**Catalogue claim**

Atom numbering, bond order in an input file, stereocentre perception and auxiliary policies can change program results. The propellane and fluorospiro studies provide controls. A disagreement at a remote occurrence alone need not change a final letter.

Evidence in snapshot · Lean component + Finite evidence

[propellane-bridgehead-geometry.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/propellane-bridgehead-geometry.md) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#verification-boundary)

**Assessment** Version-specific software counterexamples.

[Hedberg and Hedberg](https://doi.org/10.1021/ja00311a004) measured the parent propellane. [The project test](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/propellane-bridgehead-geometry.md) adds isotope distinctions computationally. For 5,040 heavy-bond orderings RDKit 2024.09.6, 2025.09.6 and 2026.09.3 each report 540 RR, 720 RS, 3,240 SR and 540 SS. These are results on one geometry. The reciprocal barycentric weights at the shared bridgeheads explain a geometric obstruction independently of the frequencies.

[RDKit's perception alternatives](https://www.rdkit.org/docs/RDKit_Book.html#stereochemistry), fluorospiro atom numbering and a changed VS084 auxiliary are separate tests. [VS084](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question) has different stores but a constitutionally fixed root. Compare versioned issue histories and test identical isotope, graph, handed frame and coordinate inputs at each stage.

**Next test**

Compare versioned issue histories and test identical isotope, graph, handed frame and coordinate inputs at each stage.

## H15

### Canonical records for positive tests

**Catalogue claim**

For positive conjunctions of a finite test menu, retain the inclusion-maximal accepted test sets in each descriptor fibre. A query must be witnessed by a single realization. Translation-invariant observation problems also admit a no-adaptive-gain criterion.

Evidence in snapshot · Lean component

[PositiveConjunctionProfiles.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/PositiveConjunctionProfiles.lean) · [AdaptiveOrbit.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/AdaptiveOrbit.lean) · [common-realization-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/common-realization-note.pdf)

**Assessment** Classical order structure and an elementary symmetry reduction.

[Itemset borders](https://www.cs.cornell.edu/people/dkifer/papers/DualMiner-kdd.pdf#page=2) already describe downward-closed searches by maximal accepted sets. Within each descriptor fibre, all positive conjunctions satisfied by a common witness form the downward closure of its realizable test sets. With a finite menu, the maximal sets are recoverable from that closure. [The project record](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/common-realization-note.pdf) keeps this joint witness rather than independent marginal possibilities.

[The adaptive lemma](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/AdaptiveOrbit.lean) assumes every observation equality and target equality are invariant under right translation on the entire group. A realized path determines the target at its starting state. Translate any pair to that state and translate back to get a universal fixed schedule. This uses the same homogeneous-space principle as [equivariant maps](https://www.uni-math.gwdg.de/tammo/d01.pdf#page=12). It does not cover arbitrary promises, noise or randomized costs. Search translation-invariant query complexity for the exact equality-of-fibres formulation.

**Next test**

Search translation-invariant query complexity for the exact equality-of-fibres formulation.

## H16

### Root deletion and recovering component multiplicities

**Catalogue claim**

A simple-path occurrence tree retains ancestor-return flags. Deleting its root decomposes the entries, and the inverse counting law recovers component multiplicities under the classification hypotheses.

Evidence in snapshot · Lean component

[RootDeletionDeck.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/RootDeletionDeck.lean)

**Assessment** Related path trees are established. Candidate reconstruction with richer observations.

[Weitz, §3](https://web.stanford.edu/~montanar/TEACHING/Stat375/papers/weitz2.pdf#page=8) uses self-avoiding walks with cycle-closing copies. [Krebs and Verbitsky](https://arxiv.org/pdf/1407.3175#page=4) discuss universal covers via nonbacktracking walks. [This observation](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/RootDeletionDeck.lean) stores a bit for each eligible ancestor, identifying exactly which were contacted. Peeling the root transfers the corresponding information into the remaining vertex colours.

For a classified component C with d>0 entry contacts, its observed owner count is d times its multiplicity. Division recovers the multiplicity. The generic induction also requires smaller child states, correct entry ownership, assembly from root colour and components, and readout of the child deck. This evidence is richer than an ordinary vertex-deleted graph deck. Compare cycle-closing path trees retaining the exact ancestor index, and check the graph instantiation of every induction premise.

**Next test**

Compare cycle-closing path trees retaining the exact ancestor index, and check the graph instantiation of every induction premise.

## H17

### The remaining chemical question

**Catalogue claim**

No single argument here proves every admitted ring receives the intended IUPAC assignment. Source interpretation, recursive priorities, observation domains and the meaning of permitted motion remain distinct obligations.

Evidence in snapshot · Written argument

[RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#domain-and-remaining-work) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#verification-boundary)

**Assessment** Scope statement. No universal theorem follows.

[The stated proof boundaries](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#domain-and-remaining-work) separate structural admission from coordinate calibration and chemical approval. [Blue Book P-92 and P-93](https://iupac.qmul.ac.uk/BlueBook/P9.html#92) give rules and worked cases. [Hanson et al.](https://doi.org/10.1021/acs.jcim.8b00324) explicitly withhold a recommendation on recalculating auxiliaries after promotion. That specific uncertainty is independent of where to measure Rule 1b after rerooting. A software discrepancy establishes failure of a precise invariance or equality claim. A motion theorem presupposes the class of allowed motions. Seek decisive external assignments for a tied rerooted auxiliary, a returning primary alkene and a branched Rule 4a comparison.

**Next test**

Seek decisive external assignments for a tied rerooted auxiliary, a returning primary alkene and a branched Rule 4a comparison.
