# Research notes

These working papers study what can be inferred from a molecular record, a geometric model or a measurement. Each topic links the question to the relevant manuscript, proof or calculation.

| Topic | A starting point |
| --- | --- |
| [Molecular records and descriptors](#molecular-records-and-descriptors) | [Two incompatible cage records give the same SMILES](../papers/partial-ring-stereochemistry.md) |
| [Ring geometry and motion](#ring-geometry-and-motion) | [A collision appears only when all five turns are fixed](cages-note.pdf) |
| [Measurements and reconstruction](#measurements-and-reconstruction) | [A seven-state experiment separates individual and joint returns](universal-reconstruction.pdf) |
| [E/Z reports and error correction](#ez-reports-and-error-correction) | [One 23-site ring code can correct three copying errors](ring-codes.md) |
| [Symmetry and mixtures](#symmetry-and-mixtures) | [Two populations agree on every triple and separate at four draws](ring-populations.md) |
| [Hidden signs and lattices](#hidden-signs-and-lattices) | [Seeing the lamp pattern first cuts the sensor count from seven to two](probe-placement.md) |
| [Spin and resonance](#spin-and-resonance) | [One Pauli setting determines a state in the matching subspace](clar-readout.md) |

[Project home](../../README.md) · [Proof status](../../RING_STATUS.md) · [Molecular reports](../papers/) · [Evaluator](../ring-evaluator.md) · [Mathematics](mathematics.md) · [Literature review](novelty/) · [Reproduction packages](packages/)

A proof in Lean checks a precise mathematical statement. A software replay tests a particular implementation. A structural model describes the geometry its assumptions allow. None by itself establishes historical priority or a universal chemical naming rule.

<!-- Add each new paper to its topic below. See ../../CONTRIBUTING.md for selection and evidence guidance. -->

## Molecular records and descriptors

### Six tests for molecular data

A record can leave several structures possible. Ask which ones survive every observation together. That question exposes errors in format conversion, suggests which distance to measure next and reveals when a local check can miss a contradiction.

<details>
<summary>01 · How do you test a conversion when some stereochemistry is unknown?</summary>

**Two incompatible records become the same string**

A conversion test passed all 40 fully specified configurations of a model cage. When the test included partially specified records, 36 of the 621 observations came back allowing twice as many configurations.

Two Standard InChI records for C₄₆H₇₆ differ by one sign. Each permits 20 graph configurations. None is common to both. In the tested workflow they produced the same canonical isomeric SMILES.

**After import, SMILES export and readback**

| Observation | Result |
|---|---:|
| Same identifier | 504 |
| Changed identifier, same possibilities | 81 |
| Twice as many possibilities | 36 |

**Consequence for chemistry.** Include partially specified structures in regression tests. Keep the original identifier and compare the sets of allowed configurations before and after conversion. A changed string alone would flag 81 extra cases. With the full Standard InChI retained, the recovery procedure restored all 621 identifiers in this test.

**Mathematical result.** Represent a partial observation by the set of complete assignments consistent with it, identifying allowed exchanges of the bridgeheads. The two disjoint sets of 20 prove that a decoder given only the merged string cannot recover both inputs.

**What was checked.** Lean checks the graph partition. The conversion counts come from RDKit 2025.09.6 with InChI 1.07.3 and newer stereo perception. Physical realizability of all 40 graph classes is open.

[Study 007](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/007/README.md) · [Lean · partial_observations_partition_cage](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/AlkeneNetworkSwitching.lean#L153) · [Conversion replay](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/validation/ring-chronology/check_partial_cage_exchange.py) · [Compare the records](https://www.graviterra.org/stereolib-compare) · [Input records](../papers/data/alkene-theta/partial-exchange.tsv)

</details>

<details>
<summary>02 · When is checking each ring separately enough?</summary>

**Every pair closes. The three bridges cannot.**

Three bridges join the same two benzene caps in a fixed projection. With all eight double bonds set to E, every pair of bridges can close, but each pair requires a different separation between the caps.

The caps can have only one depth separation in a single drawing. Of the 256 possible E/Z words, separate cycle checks accept 17. Only 16 admit a common assignment. Every one of the 16 has Z at site eight.

**Required depth separation in the all-E drawing**

| Observation | Result |
|---|---:|
| Bridges A and B | 0.00 Å |
| Bridges A and C | 5.12 Å |
| Bridges B and C | 5.20 Å |

**Consequence for chemistry.** When two rings share atoms, carry their coordinates from one test to the next. Otherwise the same atom can silently occupy different positions in different parts of the calculation.

**Mathematical result.** For finite simple graphs with absolute height differences in {0,…,m}, when does separate cycle feasibility imply a global assignment for every labelling? At m = 1 all graphs qualify. At m = 2 exactly the graphs without a K₄ minor qualify. At m ≥ 3 exactly the cyclically orientable graphs qualify. In a cyclically orientable graph, the edges can be directed so that each chordless cycle runs consistently in one direction.

**What was checked.** The graph classification is a written theorem. Lean checks all 256 words given the signed steps. The reduction from the synthetic C₆₈H₁₀₂ projection is separate. The model omits energy and steric screening.

[Study 002](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/002/README.md) · [Lean · word_law](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/formalizations/lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L64) · [Classification · Theorem 4](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/docs/research-notes/overlap-note.pdf) · [Try the three bridges](https://www.graviterra.org/stereolib#sl-bridges)

</details>

<details>
<summary>03 · Why can a smaller local check become conclusive?</summary>

**Shared orientation reduces the test from eight sites to five**

Two disjoint tetrahedra can each satisfy a handedness request on their own. If one check silently reflects its coordinates, the two requests may disagree in the common structure.

A tetrahedron with one vertex replaced shares three vertices with the original. Five labels suffice to compare both frames at once. A chain of these comparisons can carry one choice of handedness across a structure.

**Sharp worst-case size of a local test**

| Observation | Result |
|---|---:|
| Reflection-invariant tests | 6 labels |
| Handedness requests checked locally | 8 labels |
| One shared orientation assignment | 5 labels |

**Consequence for chemistry.** For exact coordinate validation, preserve a common choice of orientation across fragments. The intermediate reference tetrahedra can be geometric objects even when they have no stereochemical name.

**Mathematical result.** Take distinct labelled sites in three dimensions with a complete squared-distance table. The five-label criterion requires a single assignment, shared by every check, of whether each ordered quadruple has positive signed volume. It is an existence criterion. Finding a consistent assignment is a separate task.

**What was checked.** Lean proves the three bounds and examples showing each is sharp for its stated tests. With missing distances, local tests must also share one completion.

[Study 015](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/015/README.md) · [Lean · five_iff](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalAtlasFive.lean#L43) · [All three bounds](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/TetraStereo/Combinatorics/UniversalAtlasResults.lean)

</details>

<details>
<summary>04 · Which extra distances will determine the whole table?</summary>

**Count the unresolved groups to choose the next distance**

Suppose three noncollinear anchors have known distances to every site. Each remaining site has a known projection onto their plane and a known absolute height. What remains is the choice of side.

Group off-plane sites with the same projection and absolute height. Connect profiles whose relative sides are fixed by additional pair readings. With three connected components, measuring from one component to the other two settles the distance table.

**Example with three unresolved components**

| Observation | Result |
|---|---:|
| Placements up to translation and proper rotation | 8 |
| Distinct distance tables | 4 |
| Further exact pair readings needed | 2 |

**Consequence for chemistry.** Choose pairs that connect different unresolved components. Measuring within a component repeats information already fixed. A complete distance table still cannot tell a structure from its overall mirror.

**Mathematical result.** With c connected components, the 2ᶜ possible placements give 2ᵐ distinct tables, where m = max(c − 1, 0). Each new pair can merge at most two components. A spanning tree attains the bound of m extra readings. Adaptive choices cannot improve it.

**What was checked.** Assume an existing placement of distinct labelled sites in three dimensions. The Lean result uses rational anchor data. Distances to three different neighbours at each site do not supply the three common anchor rows.

[Study 016](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/016/README.md) · [Lean · fixed_optimal](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalPlaneAdaptive.lean#L80) · [Adaptive lower bound](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/TetraStereo/Combinatorics/UniversalPlaneAdaptive.lean#L62)

</details>

<details>
<summary>05 · What information is discarded when a program reports a single match?</summary>

**How many assignments tie for best?**

Consider 2,048 classes of an ideal C₇₂H₁₄₄ ring. Every pair of distinct classes has the same best error. Yet the number of hydrogen assignments attaining it takes 97 different values.

Keep carbon labels fixed. At each carbon, keep or swap its two hydrogen labels consistently. For atom pairs at most eight bonds apart, minimize the largest absolute discrepancy in squared distances. Count every assignment attaining that minimum. The two examples below flip the same site in a pattern of twelve carbon heights.

**Optimal assignments after one change**

| Observation | Result |
|---|---:|
| Flip one site from a uniform pattern | 512,000,000,000 |
| Flip the same site from an alternating pattern | 385,271,988,224 |

**Consequence for chemistry.** When a fit is ambiguous, retain the multiplicity and the error definition. Using ordinary distances instead of squared distances gives 4,096 optimal assignments for every distinct pair in this model. That change erases the signal.

**Mathematical result.** For these 2,048 classes, exact multiplicities from five fixed reference comparisons suffice in the worst case. Four suffice when a later reference may depend on earlier answers. Both minima come from finite searches.

**What was checked.** The separate Lean result proves eleven-query recovery assuming a transfer formula. The sharp four- and five-query results are computational. Experimental access to exact multiplicity remains open.

[Study 018](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/018/README.md) · [Lean · eleven_iff](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalGaugeProbe.lean#L162) · [Model and search](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/docs/research-notes/geometry/gauge/README.md) · [Decode a ring](https://www.graviterra.org/stereolib#sl-counts)

</details>

<details>
<summary>06 · How much geometry can a pooled description lose?</summary>

**A fourth carbon reveals what every triangle missed**

Two model rings have identical indexed R/S assignments and identical inventories of element-labelled triangles, including hydrogen. A particular four-carbon shape occurs three times in one model and twice in the other.

Each triangle retains three distances. Pooling the triangles discards which corners they share. A four-site test keeps six distances tied to the same four corners. Here the difference survives rounding each carbon distance to the nearest picometre.

**One four-carbon shape after rounding**

| Observation | Result |
|---|---:|
| First model in the paper | 3 matches |
| Second model in the paper | 2 matches |

**Consequence for chemistry.** Use the pair to test any molecular descriptor built only from these pooled triangles and R/S assignments. It must give both models the same value. Retaining common atom indices changes the problem.

**Mathematical result.** The analogous pitch problem counts translated patterns around a circle. In the 24-step family of 172 rotation classes with one note per opposite pair and known pair counts, four fixed clockwise quartet tests or two adaptive tests recover a pattern up to rotation.

**What was checked.** The molecular construction and the musical census have different proofs and different stencils. The pitch pair has a published precedent in Jan Simon’s thesis, Example 3.15. The rounded test is a finite calculation on exact model coordinates.

[Study 008](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/008/README.md) · [Four-carbon verifier](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/verification/rounded_shape.py) · [Musical census](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/008/MUSIC-MATH.md) · [Try the musical test](https://www.graviterra.org/discoveries#gt-music)

</details>

### Which parts of a molecular record matter?

**A fused triene.** In the [occurrence reader](../../TetraStereo/Engine/RingAlkeneForgetting.lean#L74), four of the eight input words lead to refusal. When the two remote readings differ, the central bit gives E or Z. [Three states suffice](../../TetraStereo/Engine/RingAlkeneForgetting.lean#L98) for that descriptor. The [planarity examples](../../TetraStereo/Engine/RingAlkenePlanarity.lean) show why a geometric test can still need more information.

**A cyclooctene diol.** Within the stated probe menu, [one pair of distances](../../TetraStereo/Engine/RingDiolChoice.lean#L92) settles both readings, up to swapping the probes. [Sensitivity](../../TetraStereo/Engine/RingDiolSensitivity.lean) and [ensemble measurements](../../TetraStereo/Engine/RingEnsembleNOE.lean) ask separate questions.

The other [source additions](../../RING_STATUS.md#source-inventory-on-31-december-2026) include [decalin frames](../../TetraStereo/Combinatorics/UniversalMolSpellingFrames.lean), [molecular records](../../TetraStereo/Combinatorics/UniversalMolMobileSource.lean), [valence and crystal coordinates](../../TetraStereo/Combinatorics/UniversalMolValenceCrystalReplay.lean) and [which readings a saved answer can omit](../../TetraStereo/Combinatorics/UniversalStereoErasureExample.lean).

### Two numerical checks

- [Neutron geometry](../../tools/ring_neutron.py) reconstructs a signed twist of −19.59936° for one image using [Ermer and Mason’s published coordinates](https://doi.org/10.1107/S0567740882008322). Run `python3 -B validation/check_ring_neutron.py` to [compare both calculations](../../validation/check_ring_neutron.py), check all 15 distances and invert the coordinates.
- The [readback test](../../validation/ring-chronology/check_direction_flip_deck.py) uses generated carbon rings with 4, 6, 8 or 10 double bonds. With RDKit 2025.09.6 and legacy stereo perception, 680 of 1,360 indexed words changed on the default read and none changed when explicit hydrogens were retained. Pooling reports across rotations recovered all 127 classes up to rotation and reflection. Run `python3 -B validation/ring-chronology/check_direction_flip_deck.py` in a fresh process with that configuration.

<details>
<summary>Atom correspondence, isotope effects and alkene priorities</summary>

### When do all observations fit one structure?

- [A common realization (PDF)](common-realization-note.pdf) asks when several observations have a single molecular witness. [Lean proof](../../TetraStereo/Combinatorics/CommonRealization.lean)
- [Triene parity (PDF)](triene-observation-design-note.pdf) uses two binary choices to impose a joint condition on three double bonds. [Pose records](../papers/data/triene-observation-design/)
- [Alkene geometry from projections (PDF)](projected-alkene-note.pdf) derives which E/Z words can survive ring closure. [Symmetry and depth (PDF)](polyene-symmetry-depth-note.pdf) asks when a single record describes the entire set.
- [Shared ring junctions (PDF)](shared-junctions-note.pdf) follows a decision along two ring paths. In a related [spiro study](../../RING_STATUS.md#testing-an-encoding-against-allowed-motions), 471 records reduced to 470 sets of possible completions.
- [Partial cage records](../papers/partial-ring-stereochemistry.md) recover 621 observations from Standard InChI. [Directional SMILES](../papers/cyclic-directional-smiles.md) explains when explicit hydrogen is essential.
- [Alkene circuits](../papers/alkene-circuit-parity.md) and [networks of paired subunits](../papers/alkene-network-switching.md) track distinctions shared by several double bonds.

### Which atoms must correspond?

- [Cyclic registration (PDF)](cyclic-registration-note.pdf) gives a 48-carbon ring where every three of four features can be matched, yet no one map matches all four. [How far must a joint reading extend? (PDF)](registration-distance-note.pdf) studies the distance between the sites being compared.
- [Coupled stereogenic units (PDF)](common-frame-transport-note.pdf) follows one atom correspondence across linked metal centres. [Structure files](../../validation/ring-chronology/dinuclear-helicate-structures/README.md)
- [Mirror symmetry in branched glycans (PDF)](glycan-mirror.pdf) tests which exchanges match a sugar to its mirror. [Cyclic sugar names (PDF)](cyclic-glucan-names.pdf) accompanies the [8,256-graph naming test](../../RING_STATUS.md#cyclic-sugar-names-and-mirror-symmetry). See also [four database name collisions](../papers/glycan-name-collisions/).
- [Cubane isotope patterns (PDF)](cubane-isotope-chirality-note.pdf) shows how four groups of labels distinguish a mirror even when any three admit a match. [Coordinates and comparisons](../papers/data/cubane-isotope-chirality/)

### When can one isotope change a descriptor?

- [Two equivalent carbon sites](../papers/crosslinked-alkene-equal-arrivals.md) give opposite E/Z assignments at fixed coordinates. The report includes the placement rule for a family of cages.
- [A cycle in isotope priority (PDF)](isotope-priority-note.pdf) traces a software disagreement across 24 equivalent SMILES. [Reproduction](../../RING_STATUS.md#when-isotope-comparisons-give-a-cycle)
- [Isotope placement in carbon cages (PDF)](isotope-cage-note.pdf) derives the prism comparison. It cites a companion draft for background. [Pentaprismane (PDF)](prism-mass-note.pdf) isolates a single substitution, and [carbon and hydrogen together (PDF)](joint-isotope-note.pdf) shows what adding deuterium changes.
- [Isotope transfer at Rule 4a (PDF)](late-isotope-note.pdf) examines why different implementations disagree at a later stage of the comparison.

In the crosslinked cage study, Lean checks the interval arithmetic. The molecular reduction is a written argument. [Site diagram](../papers/data/crosslinked-alkene/balanced-sites.svg) · [Lean](../../validation/ring-chronology/CrosslinkedSpanWidth.lean) · [Molecular replay](../../validation/ring-chronology/check_crosslinked_span_widths.py)

### How are the two ends of a double bond ranked?

- [Fresh comparisons at both ends (PDF)](first-return-correction-note.pdf) explains why the root matters. [Octylcyclooctene example](../papers/octylcyclooctene-root-assignment.md)
- [Equivalent alkene sites (PDF)](alkene-orbit-note.pdf) tests whether assignments respect atom exchanges. [Programmed ring priorities (PDF)](programmable-ring-priorities-note.pdf) uses symmetry to check reported E/Z patterns.
- [An unmarked fork (PDF)](unmarked-fork-note.pdf), [three children (PDF)](three-child-rule4a-note.pdf) and [identical child labels (PDF)](tied-child-rule4a-note.pdf) isolate how recursive auxiliary comparisons affect the final descriptor. [Molecular replays](../../RING_STATUS.md#when-six-child-descriptors-give-opposite-alkene-assignments)

</details>

## Ring geometry and motion

[**Manuscript and verification archive**](../manuscript/) · [16-page introduction](../manuscript/original/manuscript.pdf) · [Integrated draft](../manuscript/integrated/manuscript.pdf) · [Supplementary datasets](../manuscript/supplements/) · [Verification guide](../manuscript/#verification-packages)

[Flip a projected ring](https://www.graviterra.org/discoveries#four-marks) · [Tilt the chair and boat](https://www.graviterra.org/stereolib#sl-view) · [Release one turn](https://www.graviterra.org/stereolib#sl-turns)

**[Eighteen studies on ring geometry](geometry/)** · Try [identifying a ring from tied matches](https://www.graviterra.org/stereolib#sl-counts), [reconstructing a missing squared distance](geometry/choice/) or [checking whether local matches fit together](geometry/path/). Each study has a replay guide, a download and links to the relevant Lean statements.

### What does halving displacement noise buy?

In a fixed midpoint scheme the information about a launch velocity doubles asymptotically. For revealed timing schedules satisfying the stated Brownian invariance principle, the same comparison has limiting gains of one and four with equal probability. The [two preprints and proof guide](mathematics.md#split-langevin-dynamics-and-brownian-switching) distinguish the limiting Brownian law, the molecular model and the steps that remain written arguments.

<details>
<summary>Local constraints, projections, cages and motion</summary>

### Which local choices can fit together?

**[When every small set of ring orientations fits](cages-note.pdf)** In an ideal strip with equal bond lengths and tetrahedral angles, five turns on 21 carbon atoms force a collision. Any four fit. In longer strips, the minimum distance between nonbonded carbons determines whether tests on pairs of turns suffice. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-theorems.zip) · [Try all five releases](https://www.graviterra.org/stereolib#sl-turns) · [Lean](../../TetraStereo/Combinatorics/HexagonResults.lean)

**[When every ring closes but the molecule cannot](overlap-note.pdf)** In a fixed projection of a C₆₈H₁₀₂ model, each pair of paths can close with every alkene E. The three required cap separations disagree. Site 8 must be Z in a complete placement. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-overlap.zip) · [Rotate the bridges](https://www.graviterra.org/stereolib#sl-bridges) · [Pascal coordinate studies](../papers/pascal-bridges.md)

### Which shapes can move into each other?

- [Configuration spaces](../../RING_STATUS.md#testing-an-encoding-against-allowed-motions) combine continuous motion with one permitted atom exchange. [Lean reduction](../../TetraStereo/Combinatorics/ConfigurationSpaceCells.lean)
- [Signed bends and mirror motion (PDF)](puckering-note.pdf) proves the four-sign-change criterion near a strictly convex planar ring with fixed lengths. [Exact examples](../../RING_STATUS.md#ring-bends-at-fixed-bond-lengths)
- [Six-site classification](../papers/six-vertex-subgraphs.md) covers all simple graphs on six labelled vertices in the straight-edge model. See the [unknotted chiral cage](../papers/six-vertex-cage-colours.md), [28-component certificate](../papers/six-vertex-28-certificate.md) and [seven-site limit](../papers/heptagon-motion.md).
- [Removing side chains](../papers/tetrahedral-ring-core.md) reduces motion tests with local hands. The [diether study](../papers/straight-bond-ring-configurations.md) finds 36 classes among 48 deposited structures and 46 after including reflections. [Short-ring classifier](../papers/short-ring-motion-names.md)
- [Whitehead links](../papers/alkene-whitehead-stereochemistry.md) distinguish embeddings at fixed E or fixed Z. [Betweenanenes](../papers/betweenanene-bridge-stereochemistry.md) and [isotope placements](../papers/betweenanene-isotope-patterns.md) connect the model to experimental examples.

### Can four marks describe a whole spatial ring?

[**One direction and four marks determine a spatial ring**](four-marks.pdf) · [Try a flip](https://www.graviterra.org/discoveries#four-marks) · [Proofs and data](https://github.com/graviterra/mathematics/tree/main/preprints/four-marks/2026-12-16) · [Lean theorem](../../TetraStereo/Combinatorics/UniversalMolFluxDepthRingPhysical.lean)

A drawing and 22 edge lengths admit **705,432** closed lifts. Only **2,730** avoid all unintended intersections. Each surviving lift is determined by one direction and four marked positions. Change one vertex at a time and the marks slide along a path. The two components each contain **1,365** lifts, with a maximum shortest distance of **44** flips.

The drawing fixes every projected site. The result counts labelled polygons with zero-thickness edges. It makes no prediction about stable chemical conformations.

### Eight further studies in ring geometry

* **What can a measurement miss?** Explore [a pucker reversal at one irrational length](geometry/guard/), [a chiral ring and an achiral ring with identical pooled triangles](geometry/modes/ring-triangles.md), [why three distances can miss the chair](geometry/noise/) and [when handedness has a continuous sign](geometry/orbits/).
* **Which drawings fit?** Compare [eliminating a bridge site](geometry/hinges/) with [requiring every site to have room](geometry/packing/). See how [one common drawing supports a table of answers](geometry/binary/) and [which lengths realize a requested table](geometry/design/).

The [geometry catalogue](geometry/) connects each question to a research note, a Lean entry point and a portable replay package. The scope is the stated spatial constraints. A feasible drawing alone does not establish chemical stability.

[The cube and its critical length](geometry/guard/guard-bridge.md) · [Precision and number base](geometry/guard/guard-precision.md) · [Lean statements](../../TetraStereo/Combinatorics/UniversalGuardResults.lean) · [Triangle calculation](../../tools/ring_triangle_audit.py)

### What can you recover from a drawing?

**[What can one view of a ring determine?](all-views.md)** An ideal chair and a boat share one labelled drawing. Tilt the view to separate them, see which measurements work in every direction and explore how a branched sugar can require 38 readings or only three. [Diagram](../../assets/chair-and-boat.svg) · [Interactive view](https://www.graviterra.org/stereolib#sl-view) · [PDF](view-note.pdf) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/all-views.zip)

**[Three methylenes and the stereochemistry of a whole ring](mix-note.pdf)** asks how much a small change in a drawing can hide. Two projections agree on every three-site reading and share no four-site configuration. [Coordinates and replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/common-parity.zip) · [Try the four sites](https://www.graviterra.org/stereolib#sl-four-overview) · [Listen](https://www.graviterra.org/stereolib#sl-music) · [Music and measurement](music-and-rings.md)

**[One drawing, 63 E/Z patterns](projected-rings.md)** shows why every five-site assignment can work while one six-site combination fails. It includes Python replays and a construction mixing [R/S, E/Z and M/P](projected-rings.md#how-three-carbon-positions-control-a-whole-ring).

- [One drawing, sixty-three E/Z words (PDF)](lift-note.pdf) proves a general construction for prescribed patterns and their multiplicities under depth reversal.
- [Three notes, four configurations (PDF)](orient-note.pdf) connects methyl distances to constraints on a whole mixture and gives sharp six- and eight-atom bounds in a symmetric ring family.

### How many configurations can share a ring shape?

**[Two shapes cover 256 configurations](ring-shapes.md)** walks through the 18-carbon example, [the two assignments lost under exact staggering](ring-shapes.md#two-configurations-that-need-the-ring-to-twist) and the coordinate and name checks. [Diagram](../../assets/ring-shapes.svg) · [All 256 names](../papers/data/ring-flex/chemistry/molecules/names.tsv)

- [Flexible rings (PDF)](flex-note.pdf) proves a sharp maximum of 192 configurations on one backbone under explicit distance constraints. [Names and molecular records](../papers/data/ring-flex/chemistry/molecules/)
- [Diamond-lattice rings (PDF)](diamond-note.pdf) finds two eight-site obstructions that no seven-site test detects. Linked chair records can also encode an arbitrary exact-cover problem. [Enumeration](../papers/data/diamond-transport/chemistry/logic/ring18.json)

</details>

## Measurements and reconstruction

### Which hidden operations can a measurement distinguish?

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra · 22 December 2026

The [six-paper collection](https://github.com/graviterra/mathematics/tree/main/preprints/reconstruction/2026-12-22) pairs each statement with its hypotheses, replay records and remaining questions. The 833 Lean modules included here match the recorded source hashes. The collection identifies work outside that set separately.

| Paper | Entry points |
| --- | --- |
| Scalar exchange | [Concrete involution](../../TetraStereo/Gaussian/ScalarIntrinsic.lean) · [Maximal distance](../../TetraStereo/Gaussian/ScalarMaximal.lean) |
| Prediction | [Degree law](../../TetraStereo/Gaussian/ScalarSevenLaw.lean) · [Twelve copies](../../TetraStereo/Gaussian/ScalarRealTwelve.lean) |
| One additional observation | [Projective recovery](../../TetraStereo/Gaussian/ProbeSeven.lean) · [Ambiguity at every rank](../../TetraStereo/Gaussian/ProbeSpectrum.lean) |
| Independent composition | [Realization](../../TetraStereo/Replication/Realize.lean) · [Least generators](../../TetraStereo/Replication/Basis.lean) |
| Weighted paths and delay | [Joint margin](../../TetraStereo/Replication/GraphMargin.lean) · [Integer targets](../../TetraStereo/Replication/GraphExtrema.lean) · [Pentagon](../../TetraStereo/Replication/GraphPentagon.lean) · [Weighted cycles](../../TetraStereo/Replication/SplitExact.lean) · [Gap dichotomy](../../TetraStereo/Replication/SplitDichotomy.lean) |
| Tensor reconstruction | [Finite families](../../TetraStereo/Gaussian/TensorDetection.lean) · [Sharpness for laws](../../TetraStereo/Gaussian/TensorDetectionLawSharp.lean) |

### What can failed permutations reveal?

Count the relative permutations between pairs of failed trials within each structure. The highest bins of the pooled histogram recover exactly the symmetries common to every structure. To recover the entire population of surviving groups, one joint success count for each generated subgroup is sufficient and necessary in the unrestricted worst case. An ideal fixed-length framework attains this bound for a specified action on its tips.

[Research note](https://github.com/graviterra/mathematics/tree/main/preprints/ring-branching/2026-12-19-counts) · [Pooled failures](../../TetraStereo/Combinatorics/UniversalRingNetworkSensorPool.lean#L30) · [Counting theorem](../../TetraStereo/Combinatorics/UniversalRingNetworkSensorDesign.lean#L43) · [Contact example](../../TetraStereo/Combinatorics/UniversalRingNetworkSensorRealized.lean#L41) · [Reproduction package](packages/ring-counts.zip)

### Can a contact map retain a symmetry that a molecule loses?

Keep every bond length fixed. The squared distances and equality comparisons between readings determine which observation groups can remain when all nonidentity metric symmetries of the graph disappear. The same criterion tells when retention is inevitable. In an ideal 14-site hydroquinone model, fixing the bond angles excludes exactly the endpoint of the admissible error interval at 0.3127 Å². The bound concerns independent errors on squared distances with a 2.90 Å contact cutoff.

[Survival criterion](https://github.com/graviterra/mathematics/blob/main/preprints/ring-branching/2026-12-19/docs/papers/ring-branching/survival.md) · [Exact group theorem](../../TetraStereo/Combinatorics/UniversalRingNetworkSensorJoint.lean#L174) · [Hydroquinone proof](../../TetraStereo/Combinatorics/UniversalRingNetworkSensorBoundary.lean#L53) · [Two manuscripts and interactive models](https://github.com/graviterra/mathematics/tree/main/preprints/ring-branching/2026-12-19) · [Reproduction package](packages/ring-branching.zip)

[Two readings on a four-rod ring](one-base-for-every-ring.pdf) · [Test two walks](../../TetraStereo/Combinatorics/UniversalMolPortExample.lean) · [Reference matching](geometry/gauge/) · [Readout limits](what-an-optimal-reading-must-forget.pdf) · [Period recovery](https://www.graviterra.org/findings#memory)

<details>
<summary>Distances, reconstructions and shared observations</summary>

### Can one number identify a ring?

[**One base for every ring**](one-base-for-every-ring.pdf) · [**What an optimal reading must forget**](what-an-optimal-reading-must-forget.pdf) · [Lean proofs and sources](https://github.com/graviterra/mathematics/tree/main/preprints/ring-readings/2026-12-16/)

Take four unit rods joined in a loop. Two readings at +1 and −1 recover its shape up to proper motion and the eight ring symmetries. Each reading alone loses information. With one continuous invariant reading, a gain limit of one and error of ±1.5, every optimum must ignore the shorter diagonal. The loss measures ambiguity in sorted squared diagonals.

### Can two paths close from the same starting state?

**[Universal reconstruction of finite systems of reversible moves](https://github.com/graviterra/mathematics/tree/main/preprints/reversible-reconstruction/2026-12-18/)** · [Original PDF, 16 December](universal-reconstruction.pdf) · [Palomar archive](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-19-000304-v1%2Ff506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e) · [Mathematical argument and files](https://github.com/graviterra/mathematics/tree/main/preprints/reversible-reconstruction/2026-12-16/) · [Lean theorem](../../TetraStereo/Combinatorics/UniversalMolPortDoubling.lean)

The 18 December revision is available as [Hexagon 2612.04501](https://hexagonmath.org/2612.04501). Palomar registered Theorem 1 and its five-word case under [PALOMAR-2026-12-19-000304 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000304&version=1).

In Section 8, two seven-state networks give the same return count for every individual walk. Require two walks to return from the **same start** and the counts become one and zero. The example leads to a general reconstruction theorem. For up to 8,597 states, testing all permitted combinations of at most five walks identifies a system of named reversible moves up to relabeling. Moves may be blocked. [Example](../../TetraStereo/Combinatorics/UniversalMolPortSharp.lean) · [Executable comparison](../../TetraStereo/Combinatorics/UniversalMolPortExample.lean)

The ring construction in Section 9.1 counts assignments in a discrete model. Applying it to a particular molecule requires separate geometric evidence. See [common realization](common-realization-note.pdf) and [common frames](common-frame-transport-note.pdf).

### How much can one distance reveal?

**[When should a measurement change the next question?](adaptive-note.pdf)** For a five-carbon ring with 16 possible shapes, choosing a second atom pair after the first reading identifies every shape. Choosing both pairs in advance yields at most 12 different answers. Use the two-page guide to follow one shape through the measurements. [Choose the second distance](https://www.graviterra.org/stereolib#sl-contact) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/atom-distances.zip) · [All four branches](atom-distances.md#can-the-first-answer-tell-you-what-to-measure-next) · [Lean comparison cost](../../TetraStereo/Combinatorics/CertificateCost.lean)

**[What a distance says about stereochemistry](atom-distances.md)** Two models of a chain of nine rings differ at three junctions. The distance between the terminal carbons rounds to the same value at six decimal places. In a chain of thirteen rings, one exact distance distinguishes 16,777,216 shapes up to congruence. [Try rounding the measurements](https://www.graviterra.org/stereolib#sl-distance) · [PDF](atom-note.pdf) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/atom-distances.zip)

### What changes when observations share a witness?

[15 research packages in Graviterra Mathematics](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/) include proof sources, evidence and replay instructions. The numbered catalogue and the [geometry studies](geometry/) retain their original scope.

- **Rings in motion.** [One fixed chain](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/moving-rates/) represents all attainable joint rates of a supplied polynomial system. A [monotone hinge](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/moving-profiles/) can alternate between tests without reversing its measured direction.
- **What a small residual can hide.** [Eight linked trienes](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/fiber-connected/) have a unique exact solution. Another assignment stays at least 1/4 away while satisfying each equation within 2⁻¹³¹⁰⁷².
- **What pooled observations lose.** [Inspect the two damaged rings](https://www.graviterra.org/findings#memory). For nonconstant binary patterns of period 2, 3, 5 or 7 with up to 29 signs changed, [three exact counts recover the period on 210 sites](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-witnesses/2026-12-16/). At 1,470 sites, [two different sources can agree at every tick](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/four-counts/). A four-site measurement distinguishes that pair.
- **How two rings encode multiplication.** [Connected triene circuits](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/triene-circuits/2026-12-15/) extend to [every formal order](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/triene-jets/2026-12-15/). An [exact rational step](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/closed-search/2026-12-15/) preserves feasibility for the specified spherical search.

The ring dynamics and measurements in these papers are mathematical models. They supply no experimental demonstration of physical probes or general chemical realizability.

### When do identical measurements hide a different ring?

[Two chords that tell rings apart](music-and-rings.md) shows why the very same four-note shapes that share all six intervals can settle every remaining ambiguity in a 24-site ring test.

[When two rings have the same triangles (PDF)](fiber-note.pdf) exhibits configurations with matching indexed R/S assignments and matching inventories of element-labelled triangles. Four-carbon distances reveal the difference. The [replay package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/shape-fiber.zip) includes molecular records, a decoder and a listening example using musical intervals.

</details>

<details>
<summary>Binary rings, prime lengths and reconstruction bounds</summary>

### Which measurements recover a ring?

Move one mark on an eleven-site ring. Every four-site parity count stays the same. One six-site reading gives **52 versus 68**. Under this measurement rule, the exact order varies even among prime lengths. Lean verifies orders **2, 4 and 6** for lengths **3, 7 and 11**.

[![Two eleven-site rings agree at order four, then separate at order six.](https://raw.githubusercontent.com/graviterra/mathematics/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/eleven.svg)](https://github.com/graviterra/mathematics/tree/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/four-site-recovery/ELEVEN.md)

The first separating order for any two inequivalent rings is the multiplicity of one polynomial root. The proof covers binary patterns with no chosen origin, generator or color orientation. Physical molecules may distinguish more than this model observes.

[**Read the paper**](https://github.com/graviterra/mathematics/blob/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/ring-order-law.pdf) · [Lean proof](../../TetraStereo/Combinatorics/FourLawPolynomial.lean#L69) · [Check the parity counts](../../TetraStereo/Combinatorics/FourSix.lean) · [Download the proof package](https://raw.githubusercontent.com/graviterra/mathematics/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/reproduction.zip) · [All three studies](https://github.com/graviterra/mathematics/tree/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/)

[**Twelve offsets determine a binary ring of prime length**](mathematics.md#twelve-offsets-determine-a-prime-ring) · Michael J Reale, Ph.D. and ChatGPT Astra · Graviterra · [Lean statements](../../TetraStereo/Combinatorics/FourLawRingProof.lean) · [Manuscript](https://github.com/graviterra/mathematics/blob/1b70860bbd28ee1888ca6edba9241c22d09fe299/preprints/ring-order/2026-12-21/prime-rings.pdf) · [646-module archive](https://raw.githubusercontent.com/graviterra/mathematics/1b70860bbd28ee1888ca6edba9241c22d09fe299/preprints/ring-order/2026-12-21/reproduction.zip)

[**Direction selection and growth on prime rings**](mathematics.md#when-decay-turns-into-growth) gives a [symmetry test](../../TetraStereo/Combinatorics/FourLawXResults.lean), [proof guide](https://github.com/graviterra/mathematics/tree/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/ring-order/2026-12-16/direction) and [29-site calculation](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/ring-order/2026-12-16/direction/TURN.md). [Direction archive](https://raw.githubusercontent.com/graviterra/mathematics/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/ring-order/2026-12-16/direction/reproduction.zip)

[**Reconstructing a ring from six-site measurements**](mathematics.md#when-does-a-six-site-test-recover-a-ring) connects a [rooted test](https://github.com/graviterra/mathematics/tree/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/rooted), an [executable decoder](https://github.com/graviterra/mathematics/tree/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/decoder) and a [return theorem](https://github.com/graviterra/mathematics/tree/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/return). The proofs characterize when the decoder succeeds. The [finite examples](https://github.com/graviterra/mathematics/tree/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/return/EXAMPLES.md) are separate exact calculations. [Decoder](../../TetraStereo/Combinatorics/FourLawUExecute.lean#L24) · [Convexity](../../TetraStereo/Combinatorics/FourLawWConvex.lean#L45) · [Return archive](https://raw.githubusercontent.com/graviterra/mathematics/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/return/reproduction.zip)

A safe prime *p* has (*p* − 1)/2 prime as well. The [selector supplement](https://github.com/graviterra/mathematics/tree/943bbcec5e03b5db2ca249381cd0ae8fa5c0d73e/preprints/ring-order/2026-12-16/selector) determines exactly which binary words cannot isolate a pair of opposite directions. Six sites per reading suffice at every safe prime. The [Lean theorem](../../TetraStereo/Combinatorics/FourLawQConstant.lean#L62) is sharp over this family. [Centred symmetry](../../TetraStereo/Combinatorics/FourLawQDilation.lean#L51) · [Exact count](../../TetraStereo/Combinatorics/FourLawQCensus.lean#L27) · [Proof archive](https://raw.githubusercontent.com/graviterra/mathematics/943bbcec5e03b5db2ca249381cd0ae8fa5c0d73e/preprints/ring-order/2026-12-16/selector/reproduction.zip)

[At length 31](../../TetraStereo/Combinatorics/FourLawQResults.lean#L16), twelve sites suffice for all words and six for a certified example. [Remaining criterion](../../TetraStereo/Combinatorics/FourLawQBoundary.lean#L20)

The earlier [prime ring supplement](https://github.com/graviterra/mathematics/tree/bccb177e9323c94d4cf2b0b492e9aa20aded8d9e/preprints/ring-order/2026-12-16/prime) proves a uniform order of 18 for prime lengths. It also finds an [eight-site certificate](../../TetraStereo/Combinatorics/FourLawPEight.lean#L40) and verifies a [specific 31-site word](../../TetraStereo/Combinatorics/FourLawPResults.lean#L16) against every rival. [350-module archive](https://raw.githubusercontent.com/graviterra/mathematics/bccb177e9323c94d4cf2b0b492e9aa20aded8d9e/preprints/ring-order/2026-12-16/prime/reproduction.zip)

[Four-site recovery](../../TetraStereo/Combinatorics/FourResults.lean) identifies a repeating block length under the stated error promises. For the entire observed arrangement, [no constant order suffices](../../TetraStereo/Combinatorics/FourRiseResults.lean). The [Fourier proof](../../TetraStereo/Combinatorics/FourLawFUpper.lean) gives a uniform bound for any family with bounded distinct-prime counts and proves the converse. [Upper bound](../../TetraStereo/Combinatorics/FourLawFUpper.lean#L15) · [Family criterion](../../TetraStereo/Combinatorics/FourLawFUpper.lean#L25) · [Fourier archive](https://raw.githubusercontent.com/graviterra/mathematics/f98774935d330d642ccd2d49e7cdc3f50d536113/preprints/ring-order/2026-12-16/fourier/reproduction.zip) · [Proof guide and replay](https://github.com/graviterra/mathematics/tree/f98774935d330d642ccd2d49e7cdc3f50d536113/preprints/ring-order/2026-12-16/fourier)

The [exact order theorem](../../TetraStereo/Combinatorics/FourLawResults.lean) gives a finite calculation at each length. [Paper, three studies and reproduction packages](https://github.com/graviterra/mathematics/tree/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/)

</details>

## E/Z reports and error correction

[Change one letter](https://www.graviterra.org/stereolib#sl-repair) · [Try an adaptive measurement](https://www.graviterra.org/stereolib#sl-last) · [Compare drawings](parity-test.md)

<details>
<summary>Feasibility, hidden signs and coding bounds</summary>

### What can four reports tell us together?

**[Four reports cancel. One site stands out.](quartets-note.pdf)** On a 96-carbon ring, 31 of 32 depth outcomes allow an even split of E and Z at every site. One forces all four reports to agree at site 1. [Try it](https://www.graviterra.org/stereolib#sl-quartets) · [Check all 85,344 quartets](../../validation/ring-chronology/check_ring_quartets.py) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-quartets.zip)

**[The algebra of four-point sums and hidden signs in rings](algebra-note.pdf)** Quadratic sign rules force a cycle through eight sites. The seven-site counterexamples have higher degree. [Try the six signs](https://www.graviterra.org/stereolib#sq-ring) · [The two bounds](../../RING_STATUS.md#how-far-from-a-cycle) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/algebra-rings.zip)

**[Sharp four-point bounds and the hidden signs of rings](limit-note.pdf)** How many output sums are possible when four binary inputs cancel? The exact minimum for five output bits can be 16, 17 or 21 depending on input dimension. [Assumptions and table](../../RING_STATUS.md#the-question-under-unique-depth-assignments) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/dillon-limit.zip)

**[Four-point sums and the uniqueness of ring lifts](unique-note.pdf)** If each report fixes its depth signs up to reversal, a parity failure requires a forest of at least seven trees. The six-site classification uses 493,457 search states. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/unique-sections.zip)

### Can six E/Z letters and two comparisons reveal the whole pattern?

**[Eight questions for 161 depth assignments](readings-note.pdf)** Three patterns share all eight letters. Keeping six and comparing depth signs twice identifies every pattern on this drawing. [Try the example](https://www.graviterra.org/stereolib#sl-readings) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/depth-readings.zip) · [Independent check](../../validation/ring-chronology/check_depth_readings.py)

### When can a parity test accept an impossible report?

**[Parity on the original ring](direct-note.pdf)** Any seven letters determine the eighth. An integer test can lose that rule, even when every site participates. The note also studies which checks can be kept without adding sites. [Evidence and scope](../../RING_STATUS.md#eight-questions-for-161-depth-assignments) · [Replay 289 coordinate records](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/direct-sections.zip)

**[Which parity checks survive ring closure?](full-note.pdf)** Two drawings permit the same 128 strings. On one drawing a shortcut admits all 256. The general theorem classifies the checks that can survive when extra independent sites are allowed. [Try the eight letters](https://www.graviterra.org/stereolib#sl-parity) · [How it works](parity-test.md) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-shadow.zip)

**[When parity forgets ring closure](entropy-note.pdf)** Two drawings of one 384-carbon ring allow the same 32 E/Z strings. A check using integer sums modulo two accepts exactly 32 on the first and 8,192 on the second. [Why the extra answers appear](../../RING_STATUS.md#when-parity-forgets-ring-closure) · [Reproduce all 103 coordinate records](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/direct-entropy.zip)

### What if the source drawing is missing?

**[One flexible choice saves six readings](last-note.pdf)** For two registered 32-site drawings there are 766 possible reports. A fixed plan needs 16 readings. Choosing just the last site after seeing nine letters brings that down to ten. [Try it](https://www.graviterra.org/stereolib#sl-last) · [Proof and data](last-reading.md) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/last-reading.zip)

**[How complex must the hidden signs be?](walsh-note.pdf)** One 32-site drawing admits all eight patterns on any three sites. Only 512 complete reports fit. Twelve shared binary frequencies suffice and eleven cannot work. [Compiler](../../tools/walsh_ring_closure.py) · [Scope of verification](../../RING_STATUS.md#two-drawings-and-one-flexible-reading) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/two-sign-extension.zip)

### Where should we start reading a ring?

**[When eight readings tell us more than 21](window-note.pdf)** Three starting sites let eight consecutive letters identify all 32. If you have to accept any known starting position, 22 letters guarantee recovery. The study also gives the sharp lengths for one, two and three copying errors. [Try it](https://www.graviterra.org/stereolib#sl-window) · [Proof and data](ring-windows.md) · [Checker](../../validation/ring-chronology/check_ring_windows.py) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-windows.zip)

**[What a second sign can encode](sparse-note.pdf)** Keeping only the difference between two depth signs preserves every individual letter. One such equation accepts 15 reports for seven sites. Keeping both signs allows an equation that accepts just the intended eight. [Try seven letters](https://www.graviterra.org/stereolib#sl-signs) · [Worked example](second-sign.md) · [Lean proof](../../TetraStereo/Combinatorics/ContactCoverage.lean) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sparse-frontier.zip)

### Can a ring correct a copying error?

**[Perfect codes on a single ring](flow-note.pdf)** A projected ring with 23 double bonds admits 4,096 assignments. Each of the 8,388,608 possible reports is within three changes of exactly one allowed assignment. [Try the decoder](https://www.graviterra.org/stereolib#sl-repair) · [Explore all three designs](ring-codes.md) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/flow-closure.zip)

**[What can one ring closure enforce?](code-note.pdf)** Two drawings of an 84-carbon ring agree on every pairwise test of the letters. One allows eight complete assignments, the other sixteen. [Explore the two drawings](ring-codes.md#what-can-pairwise-checks-miss) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/contact-code.zip)

**[How many sites does a parity rule need?](span-note.pdf)** A report fits every three-site test on a 64-site ring. Four letters together rule it out. Seven independent bits determine all 64 letters, with no extra double bonds needed. [Work through the example](ring-codes.md#an-impossible-report) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/affine-span.zip)

[Try hiding a letter](https://www.graviterra.org/stereolib#sl-four) · [Scope of the Lean proofs](ring-codes.md#what-lean-verifies)

</details>

## Symmetry and mixtures

[Compare mirror images](symmetry-and-counting.md) · [Reproduce a nine-site population](ring-populations.md) · [Exact counts](../papers/data/dihedral-populations/chemistry/orders.tsv)

<details>
<summary>Mirror tests and population measurements</summary>

### How many signs reveal a difference?

**[Symmetry and counting](symmetry-and-counting.md)** explains how to compare several sites under the same atom correspondence. It includes examples, exact counts and replay commands for the following studies.

- [Seven sites for a mirror, eight for a pair (PDF)](intrinsic-signs-note.pdf) gives sharp bounds on products of signs under ring symmetries. [The hardest pair of branched ligands (PDF)](intrinsic-forks-note.pdf) explains an 11-site mirror test via the Thue–Morse sequence.
- [Twin branches (PDF)](twin-branches-note.pdf) connects a difference in population probabilities to the exact number of covers. [Finite actions (PDF)](finite-actions-note.pdf) shows how to discard irrelevant atom maps.
- [Marked carbon rings (PDF)](ternary-rings-note.pdf) keeps the molecular files identical and varies which frame reversals are permitted. That changes the first distinction from 12 draws to 16.
- [Carbon skeletons (PDF)](composite-rings-note.pdf) realizes binary constraints on exchanges at fixed sites. [Moving sites (PDF)](moving-sites-note.pdf) extends the counting construction to graphs on which every measured site can move.

[720-site molecular record](../papers/data/intrinsic-signs/chemistry/ring-720/record.smi)

### What can a mixture tell us?

**[Two ring populations agree on every triple. Four draws tell them apart.](ring-populations.md)** Follow a nine-site example from coordinate files to exact probabilities, then see why ten draws suffice for rational populations at every ring size.

- [How many observations must share one atom map? (PDF)](dihedral-populations-note.pdf) gives the sharp bounds of 10, 8 and 4 under rotation and reversal, with examples attaining each. [Comparison tool](../../tools/stereo_orbit_law.py)
- [Which E/Z assignments can one ring record encode? (PDF)](tetrahedral-tethers-note.pdf) shows how two models can allow exactly the same 16 assignments while only one can sample them uniformly. [Construction and replay](ring-populations.md#same-possible-words-different-probabilities)
- [Distances measured on the same molecule (PDF)](stereo-populations-note.pdf) compares mixtures with disjoint sets of configurations and asks what joint measurements recover.
- [Observations at a metal centre (PDF)](coordination-observation-note.pdf) exhibits distinct mixtures that agree on every donor pair’s trans fraction.

[Diagram of the four draws](../../assets/ring-populations.svg) · [Exact counts](../papers/data/dihedral-populations/chemistry/orders.tsv)

</details>

## Hidden signs and lattices

[Try the five lamps](https://www.graviterra.org/stereolib#sl-probes) · [Test three sign pairs](../papers/three-sign-tables.md) · [Empty lattice simplices](novelty/brief.md#1-a-proposed-answer-to-a-published-question)

<details>
<summary>Measurement plans, prediction and hidden switches</summary>

### Where should the next measurement go?

[Try the five lamps](https://www.graviterra.org/stereolib#sl-probes) and [inspect the calculation](../papers/matched-sign-probes.md). For two specific systems one measurement chosen after seeing a nonzero pattern can replace three fixed positions.

**[Why six witnesses suffice](rankseven-note.pdf)** With three hidden bits, every nonzero class killed by two has a shortest certificate of six rows in the fully paired model. Extra unobserved signs allow eight. The two 64-sign examples agree even at all ten observed positions. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/rankseven.zip)

**[When six solutions suffice](individual-note.pdf)** A construction from binary codes explains why short generators alone do not bound the cost of representing a particular class. The real sign equations impose further restrictions. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/individual.zip)

**[A relation forced by real sign equations](fibers-note.pdf)** When all corrections occur on a central subspace under the stated slice assumptions, the real equations force an additive relation that can fail in the binary model. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/fibers.zip)

[When prediction forces a cycle](../../RING_STATUS.md#when-prediction-forces-a-cycle)

### When does an accurate prediction have to be perfect?

**[Why six failures need seven hidden bits](sixcircuit-note.pdf)** For fully paired systems through four hidden bits, an affine rule predicting the complete pinned row correctly more than nine times in sixteen forces a cycle and perfect prediction. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sixcircuit.zip)

**[When two parity patterns need seven hidden bits](phasecover-note.pdf)** When an affine prediction works on a hyperplane, a change of the odd cycle between two maximal ordinary split sets needs at least seven hidden bits. The proof also gives a balance law for partitions into subcubes. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/phasecover.zip)

**[When a progression forces a binary counter](monophase-note.pdf)** When no repeated score touches an edge, a path filling the binary span of the step masks forces every allowed move to be a carry on blocks of positions. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/monophase.zip)

**[What half the readings determine](halfcover-note.pdf)** Through four hidden bits, exact affine prediction on one reading hyperplane forces a cycle. A separate identity recovers individual weights from the sums on cells of a cube partition. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/halfcover.zip)

**[When half the readings suffice](tennext-note.pdf)** In the full sign model with a unique correction, an agreement rate strictly above 9/16 is 5/8, 3/4 or perfect. All three possibilities occur in that model. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/tennext.zip)

### Which signs can be removed from a path?

**[When every internal sign is free](collapse-note.pdf)** Through three hidden bits, an all-odd equation modulo eight forces shared signs to reverse independently. Removing them preserves the rank gap and the parity question at every denominator. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/collapse.zip)

**[A finite bound for the last internal sign](influence-note.pdf)** The common orientation argument bounds the reduced search by 15 readings for five reversal labels and 19 for six. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/influence.zip)

**[Reciprocity in ring signings](singleton-note.pdf)** Disjoint changes of zero charge have reciprocal effects under the first parity test, even if a reading has several realizations. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/reciprocity.zip)

**[Which signs inside a path can matter?](spectrum-note.pdf)** The number of internal signs that resist independent reversal is bounded by the hidden dimension alone in path forests passing the first test. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/path-sign.zip)

### Can linear equations recover the readings exactly?

**[One sign shared by three sites forces odd parity](port-note.pdf)** If one sign is shared at three distinct sites, a short list of signings certifies an odd integer point. With all arms observed, a smallest failure through binary excess three must reduce to paths. [Formal scope](../../RING_STATUS.md#when-three-sites-share-a-sign) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-sign.zip)

**[The same four readings lead to 8, 12 or 16 signings](../papers/three-sign-tables.md)** Explore all 256 three-site tables. In 192 cases the readings survive but the number of explanations changes. [Try it](https://www.graviterra.org/stereolib#sl-three) · [Check the counts](../../validation/ring-chronology/check_three_sign_tables.py)

### Can the whole tree fail when every piece passes?

**[When every proper piece preserves parity](join-note.pdf)** Two systems agree on all 512 visible words, both ranks and a cyclic group of order 16. An element of that group is 0 in one system and 8 in the other. It decides whether an integer point can have odd sum. The tree construction uses hidden arms. [Worked comparison and open question](../../RING_STATUS.md#when-every-piece-passes) · [Four replays](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/join-parity.zip)

**[Two bits across a ring cut](two-bit-note.pdf)** When every arm is observed and each even reading lifts uniquely up to reversal, two bits is the least information shared across any split. Equality identifies the splits that allow exact reconstruction from smaller pieces. The same fourteen-site factors admit three wirings with different decompositions. [Replay the factorizations](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/mixed-closure.zip)

**[Which hidden signs must change together?](mixed-note.pdf)** The extended proof bounds the size of a reduced system at binary excess three. The maximum needed for the search is 115 sites, or 92 with the specified redrawing. [Bounds and assumptions](../../RING_STATUS.md#what-full-observation-changes) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/mixed-closure.zip)

**[How a six-row failure spreads through a ring](paired-note.pdf)** At binary excess three the real and binary ranks agree through ten sites. [Ten Lean checks](../../TetraStereo/Combinatorics/ContactSextetMatch.lean) concern local substitutions and patterns. The global exclusion uses a written proof and [finite computations](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/paired-sextet.zip).

### Can we infer hidden switches from every possible answer?

**[The same ring readings without shared signs](seven-note.pdf)** Under the linear sign model, exactly three seven-site families give one opposite pair of hidden rows per even pattern and none per odd pattern. A computer-assisted proof classifies them up to site permutations, exchanges within sites and sign switches. Section 13 shows how to recover the hidden signs by choosing which full signings to observe. [Replay the census and recovery tests](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/cut-compression.zip)

**[Seven readings, fourteen signs and six witnesses](columns-note.pdf)** Two seven-site equations share the entire answer table of an ordinary cycle. One allows all sign assignments on every pair of sites. The other has two exceptions. [Two sites or seven?](probe-placement.md) · [Download the lamp experiment, replay and coordinates](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seven-columns.zip)

**[Replacing part of a ring by its exact covers](rigid-note.pdf)** A fragment can be replaced when its partial sums cover the compatible readings exactly once. The proof rules out a four-site fragment in a smallest exception. The seven-site examples above settle the existence question left open in this note. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/rigid-signs.zip)

[Seven-site scope](../../RING_STATUS.md#what-seven-sites-can-hide) · [Replay the calculation](../../validation/ring-chronology/check_seven_columns.py)

</details>

<details>
<summary>Lattice quotients, ranks and zero sums</summary>

### What can the same readings conceal?

**[One binary decoder, every rank gap](one-decoder.pdf)** Swapping two endpoints doubles or halves the number of lattice classes. At 64 vertices per side, all gaps from 1 to 25 occur at 125 edges with the same decoder and vertex degrees. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/one-decoder.zip) · [Swap endpoints](https://www.graviterra.org/stereolib#sl-swap)

**[Missing lattice classes in ring sign systems](seam-note.pdf)** For each power of two h ≥ 4, one binary space gives both the lattice quotient and the rank gap. The largest gap in this family is ⌊(2h − 3)/5⌋. The common complement gives exact binary coverage. Realizing an appropriate complement by equations remains open. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seam.zip)

**[What the observed signs cannot determine](mate-note.pdf)** With hidden arms, the observed columns can stay identical across any finite list of requested finite abelian quotient groups. A four-port question controls whether the construction can extend to fully paired systems. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/mate.zip)

**[How many hidden signs does a parity test need?](centers-note.pdf)** Eight visible signs give the first separation between the cost of representing a binary affine relation and the cost of giving every allowed word a unique witness. The minimum budgets in the separating example are three and four. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/centers.zip)

**[When 64 sign words give 92 solutions](triples-note.pdf)** For three equal triple products, three hidden signs force 28 double witnesses among 64 allowed words. A counting rule corrects the resulting bias. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/triples.zip)

**[A graph test for minimal sign equations](lengths-note.pdf)** The sums and absolute differences of coefficient magnitudes form a graph. Connectivity forces the standard solution pattern for minimal equations on disjoint triples. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/lengths.zip)

**[What pairwise measurements can recover](joint-note.pdf)** Mean and covariance recover a full affine slice of a finite product. A hidden sign can conceal a triene parity condition from every pairwise measurement. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/joint.zip)

**[Beyond three quarters of a binary cube](nonnested-note.pdf)** On a path of equal score increments with unique scores throughout the cube at the visited points, exceeding three quarters of the binary span leaves at most one independent parity constraint on the grouped positions. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/nonnested.zip)

### Which lattice groups are possible?

**[Ten sites and the ninth dimension](sixth-note.pdf)** In dimension nine, an empty lattice simplex admits exactly the finite abelian quotient groups generated by at most five elements. A related zero-sum problem needs six labels in the worst case precisely at moduli 19 and 31. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sixth.zip)

**[Which groups occur in empty simplices?](nine-note.pdf)** Prime-by-prime ranks characterize the possible quotient groups in dimensions 1–8, 10–19 and 35–41. The companion study covers dimension nine. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/nine.zip)

**[What residues determine about integer points](reslift-note.pdf)** Residue representatives recover the affine span of the integer points in a convex set. A reduction to zero sums bounds the deficit in maximal cyclicity rank of empty simplices logarithmically. [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/lengths.zip)

**[Zero sums in five dimensions](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/zakharov/threshold-2026-12-16/)** · The [empty simplex argument](mathematics.md#u03--the-logarithmic-deficit-for-empty-lattice-simplices) asks for the smallest affine rank supporting a set of a given size. In dimension five, how large can a set be if only constant selections of *p* vectors sum to zero, allowing repetitions? The [original stabilization theorem](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/zakharov/2026-12-15/) now has an [explicit Lean bound](https://github.com/graviterra/mathematics/blob/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/zakharov/threshold-2026-12-16/lean/TetraStereo/Combinatorics/ShortExactResult.lean#L103). For every prime *p* > T(106) the maximum equals the geometric quantity *L*(5). Its numerical value remains open.

**[One exceptional direction in six dimensions](https://github.com/graviterra/mathematics/tree/b3392719009b46dbf55cdea0d793389a5efc724a/preprints/zakharov/six-2026-12-18/)** · A shared linear test can still yield a rational replacement when one group has its own exceptional direction. The [molecular frame theorem](../../TetraStereo/Combinatorics/UniversalPathLoop.lean#L60) gives a second [replacement test](https://github.com/graviterra/mathematics/blob/b3392719009b46dbf55cdea0d793389a5efc724a/preprints/zakharov/six-2026-12-18/TetraStereo/Combinatorics/ZakharovSixWithSwitching.lean#L74) when local rows agree up to scale and the scales multiply to one around every cycle. [Lean reduces stabilization](https://github.com/graviterra/mathematics/blob/b3392719009b46dbf55cdea0d793389a5efc724a/preprints/zakharov/six-2026-12-18/TetraStereo/Combinatorics/ZakharovSixWithFive.lean#L31) to excluding a critical array of size *L*(6) + 1. Dimension six remains open. [Verified steps](https://github.com/graviterra/mathematics/blob/b3392719009b46dbf55cdea0d793389a5efc724a/preprints/zakharov/six-2026-12-18/docs/papers/zakharov-descent/FORMALIZATION.md) · [Complete replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/zakharov-six.zip)

**[Which results have precedents?](novelty/)** A short argument about empty lattice simplices appears to answer [a question published in 2025](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=16). Read [both directions of the proof](novelty/brief.md#1-a-proposed-answer-to-a-published-question), the earlier zero-sum bounds and the remaining priority checks.

</details>

## Spin and resonance

[When equal spectra conceal a different symmetry](https://github.com/graviterra/mathematics/blob/main/preprints/ring-branching/2026-12-19/docs/papers/spin-symmetry-return/positive-filters.md) · [Positive moment filters](../../TetraStereo/Combinatorics/UniversalSpinPositive.lean) · [Trace computations](../../TetraStereo/Combinatorics/UniversalSpinTables.lean)

| Question | Manuscript | Proof | Experiment or source |
| --- | --- | --- | --- |
| Which singlet returns in an eight-site ring? | [v2, 20 pages](spin-return-v2.pdf) · [v1, 16 pages](spin-return.pdf) | [From lattice quotients to ground symmetry](spin-return.md) | [Compare rings](https://www.graviterra.org/spin-return) |
| When can a triplet intervene? | [15 pages](v6-reentry.pdf) | [Six-spin exchange](v6-reentry.md) | [Phase diagram](https://www.graviterra.org/v6-reentry) |
| What does a measurement identify? | [83 pages](clar-readout.pdf) | [Matching singlets](clar-readout.md) | [Spin measurements](https://www.graviterra.org/clar-number) |
| What controls the energy variance? | [13 pages](v6-variance.pdf) | [Four loops](v6-variance.md) | [Exchange strengths](https://www.graviterra.org/v6-variance) |
| Do two lists of pairings give the same state? | [Note](resonance.pdf) | [Benzene](../../TetraStereo/Combinatorics/UniversalMolResonanceBenzeneKernel.lean) | [Proof package](https://github.com/graviterra/mathematics/tree/main/preprints/resonance/2026-12-17/) |

<details>
<summary>Model assumptions, results, literature and reproduction files</summary>

### Permutation cycles and ground-state symmetry at a return in total spin

Two eight-site rings have the same sequence of ground spins. Only one returns with opposite reflection parity. The difference is decided while a triplet lies below both singlets. [Exact calculations](../../validation/check_spin_symmetry_return.py) locate the crossings in these exchange models.

For a finite spin-½ Heisenberg network, fix a finite group of site permutations preserving the exchange weights. A labelled family of lattice quotient orders and those weights determine the ground energy and the group character on the entire ground space. Lean proves an exact test for a spin to disappear at the middle sample and return with a different symmetry representation, including changes in multiplicity.

[v2 manuscript](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18-v2/manuscript.pdf) · [Reconstruction proof](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/lattice-reconstruction.md) · [Lean theorem](../../TetraStereo/Combinatorics/UniversalSpinNetwork.lean#L113) · [Eight-site theorem](../../TetraStereo/Combinatorics/UniversalSpinRing.lean#L67) · [v2 reproduction ZIP](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/spin-return/2026-12-18-v2/reproduction.zip)

[Spin precedents](https://github.com/graviterra/mathematics/tree/main/preprints/spin-return/2026-12-18/docs/papers/spin-symmetry-return/loop-precedent.md) · [Mathematical precedents](https://github.com/graviterra/mathematics/tree/main/preprints/spin-return/2026-12-18/docs/papers/spin-symmetry-return/math-precedent.md) · [v1 reproduction ZIP](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/spin-return/2026-12-18/reproduction.zip)

### When the singlet returns in a six-spin magnet

A singlet gives way to a triplet and then a different singlet. We find the exact exchange window for this return, count five independent ground states at its peak and locate a later change that leaves the spin unchanged.

[Reentry precedents](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/reentry-precedent.md) · [Five-state precedents](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/multiplicity-precedent.md) · [Reproduction package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-reentry/2026-12-18/reproduction.zip)

### One Pauli pattern reveals what two axes hide

On 50 sites, **128 mutually orthogonal states** can agree on every X/Z experiment. For any finite labelled honeycomb graph with a perfect matching, the outcome probabilities of one fixed X/Y/Z pattern determine every density matrix supported on the span of matching singlets. Explore the three solid patches and see how the odds of guessing a hidden sign change with the number of copies.

[Lean theorem](../../TetraStereo/Combinatorics/UniversalMolClarXYZPauli.lean) · [Exact checks](../../validation/check_clar_successor.py) · [Source package](https://github.com/graviterra/mathematics/tree/main/preprints/clar-readout/2026-12-18)

### Four loops and the energy variance of a six-spin singlet

Four different rings describe one singlet. When the twelve exchange strengths vary, **the energy variance equals the squared distance to the nearest choice that keeps this state an eigenstate**. The four alternating sums around the rings give both quantities directly.

[Historical precedent](https://github.com/graviterra/mathematics/tree/main/preprints/v6-variance/2026-12-17/precedent.md) · [Reproduction package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-variance/2026-12-17/reproduction.zip)

### What is real about resonance?

Two lists of spin pairings on benzene give the same state, amplitude for amplitude. The six pairings have exactly one independent relation. Restrict the pairs to ring edges and the ambiguity disappears. A separate proof shows why even the pattern of zero amplitudes identifies the active ring-edge pairings of benzo[a]coronene in this model.

[Benzene proof](../../TetraStereo/Combinatorics/UniversalMolResonanceBenzeneKernel.lean) · [Fused-ring proof](../../TetraStereo/Combinatorics/UniversalMolResonanceIsolateBenzo.lean)

</details>

For the remaining chemical questions, see [the evaluator’s domain and open obligations](../../RING_STATUS.md#domain-and-remaining-work). The geometric examples and synthetic populations do not establish experimental stability or universal IUPAC correctness.
