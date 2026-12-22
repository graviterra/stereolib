# Stereolib

Stereolib is a Lean 4 library for stereochemistry. It studies which molecular configurations a record allows, when two geometries describe the same configuration and how an evaluator assigns a descriptor.

[**Research library**](docs/research-notes/) · [Try an example](#try-it-yourself) · [Evaluator guide](docs/ring-evaluator.md) · [Lean inventory](source-modules.json) · [Proof status](#status) · [Cite Stereolib](#citation-and-license) · [Apache 2.0](LICENSE)

<!-- Keep three examples here. Add new papers under their topic in docs/research-notes/README.md. See CONTRIBUTING.md. -->

## Research highlights

### What would a conversion test miss?

In a C₄₆H₇₆ cage model, a round trip from Standard InChI through SMILES and back preserved all 40 complete graph configurations. When the test included partial records, **36 of 621 observations** came back allowing twice as many configurations. RDKit 2025.09.6 with newer stereo perception and InChI 1.07.3 produced these counts. Lean checks the graph partition.

[Compare records](https://www.graviterra.org/stereolib-compare) · [Study](docs/papers/partial-ring-stereochemistry.md) · [Six tests for molecular data](docs/research-notes/#six-tests-for-molecular-data) · [Conversion replay](validation/ring-chronology/check_partial_cage_exchange.py) · [Lean partition](validation/ring-chronology/AlkeneNetworkSwitching.lean#L153)

### Any four turns fit. All five force a collision.

Five prescribed turns on a strip of fused rings force two of its 21 carbons to coincide. Release any one turn and a three-dimensional placement exists. The [model](RING_STATUS.md#when-five-turns-cannot-coexist) assumes equal bond lengths and exact tetrahedral angles. Chemical stability remains a separate question.

[Release a turn](https://www.graviterra.org/stereolib#sl-turns) · [Paper](docs/research-notes/cages-note.pdf) · [Lean theorems](TetraStereo/Combinatorics/HexagonResults.lean) · [Examples (ZIP)](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-theorems.zip)

### One Pauli pattern reveals what two axes hide

On one 50-site honeycomb patch, **128 mutually orthogonal states** give identical probabilities for every choice of X or Z at each site. For a finite labelled honeycomb graph with a perfect matching, the full outcome distribution for one fixed X/Y/Z pattern determines any density matrix supported on the span of matching singlets. Estimating that distribution can require many copies.

[Explore the measurements](https://www.graviterra.org/clar-number) · [Preprint](docs/research-notes/clar-readout.pdf) · [Proof scope](docs/research-notes/clar-readout.md) · [Lean theorem](TetraStereo/Combinatorics/UniversalMolClarXYZTomography.lean#L22) · [Pauli optimality](TetraStereo/Combinatorics/UniversalMolClarXYZPauli.lean#L26)

## Explore the research

Browse the [research notes by topic](docs/research-notes/), [manuscripts and data](docs/manuscript/), [literature review](docs/research-notes/novelty/) or [reproduction packages](docs/research-notes/packages/). The [interactive lab](https://www.graviterra.org/stereolib) lets you change the inputs and compare outcomes.

<details>
<summary>Browse studies by subject and title</summary>

**[Molecular records and descriptors](docs/research-notes/README.md#molecular-records-and-descriptors)**

- <a name="when-two-incompatible-records-become-the-same-smiles"></a>[When two incompatible records become the same SMILES](docs/papers/partial-ring-stereochemistry.md)
- <a name="one-isotope-changes-e-to-z-without-moving-an-atom"></a>[One isotope changes E to Z without moving an atom](docs/papers/crosslinked-alkene-equal-arrivals.md)

**[Ring geometry and motion](docs/research-notes/README.md#ring-geometry-and-motion)**

- <a name="can-a-cage-have-a-hand-when-every-ring-is-unknotted"></a>[Can a cage have a hand when every ring is unknotted?](docs/manuscript/)
- [Can a position record recover the launch velocity?](docs/research-notes/mathematics.md#split-langevin-dynamics-and-brownian-switching)
- <a name="can-four-marks-describe-a-whole-spatial-ring"></a>[Can four marks describe a whole spatial ring?](docs/research-notes/four-marks.pdf)
- <a name="can-every-rational-test-pass-while-a-ring-fails-to-close"></a>[Can every rational test pass while a ring fails to close?](docs/research-notes/geometry/guard/guard-bridge.md)
- <a name="can-every-triangle-agree-while-chirality-differs"></a>[Can every triangle agree while chirality differs?](docs/research-notes/geometry/modes/ring-triangles.md)
- <a name="a-chair-and-a-boat-can-cast-the-same-shadow"></a>[A chair and a boat can cast the same shadow](docs/research-notes/all-views.md)
- <a name="two-ring-shapes-cover-all-256-configurations"></a>[Two ring shapes cover all 256 configurations](docs/research-notes/ring-shapes.md)

**[Measurements and reconstruction](docs/research-notes/README.md#measurements-and-reconstruction)**

- <a name="can-one-number-identify-a-ring"></a>[Can one number identify a ring?](docs/research-notes/one-base-for-every-ring.pdf)
- <a name="can-two-paths-close-from-the-same-starting-state"></a>[Can two paths close from the same starting state?](docs/research-notes/README.md#can-two-paths-close-from-the-same-starting-state) · [Hexagon 2612.04501](https://hexagonmath.org/2612.04501) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000304&version=1) · [Palomar archive](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-19-000304-v1%2Ff506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e)
- <a name="how-many-sites-determine-a-ring"></a>[How many sites determine a ring?](docs/research-notes/README.md#which-measurements-recover-a-ring)
- [Twelve offsets determine a binary ring of prime length](docs/research-notes/mathematics.md#twelve-offsets-determine-a-prime-ring)
- <a name="can-a-ring-reveal-a-pattern-it-has-lost"></a>[Can a ring reveal a pattern it has lost?](docs/research-notes/README.md#what-changes-when-observations-share-a-witness)
- <a name="when-every-answer-ties-count-the-ways-to-get-it"></a>[When every answer ties, count the ways to get it](docs/research-notes/geometry/gauge/)
- <a name="one-distance-distinguishes-16777216-shapes"></a>[One distance distinguishes 16,777,216 shapes](docs/research-notes/atom-distances.md)
- <a name="when-should-the-first-answer-change-the-next-question"></a>[When should the first answer change the next question?](docs/research-notes/atom-distances.md#can-the-first-answer-tell-you-what-to-measure-next)

**[E/Z reports and error correction](docs/research-notes/README.md#ez-reports-and-error-correction)**

- <a name="when-must-four-reports-agree"></a>[When must four reports agree?](docs/research-notes/quartets-note.pdf)
- <a name="can-six-letters-tell-us-more-than-eight"></a>[Can six letters tell us more than eight?](docs/research-notes/readings-note.pdf)
- <a name="can-a-ring-pass-a-test-and-still-fail-to-close"></a>[Can a ring pass a test and still fail to close?](docs/research-notes/parity-test.md)
- <a name="when-a-shortcut-admits-8160-extra-answers"></a>[When a shortcut admits 8,160 extra answers](docs/research-notes/entropy-note.pdf)
- <a name="one-flexible-choice-saves-six-readings"></a>[One flexible choice saves six readings](docs/research-notes/last-reading.md)
- <a name="when-eight-readings-tell-us-more-than-21"></a>[When eight readings tell us more than 21](docs/research-notes/ring-windows.md)
- <a name="can-a-ring-correct-a-copying-error"></a>[Can a ring correct a copying error?](docs/research-notes/ring-codes.md)
- <a name="two-drawings-agree-at-any-three-sites-and-disagree-at-all-four-together"></a>[Two drawings agree at any three sites and disagree at all four together](docs/research-notes/mix-note.pdf)
- <a name="one-drawing-admits-63-of-64-ez-patterns"></a>[One drawing admits 63 of 64 E/Z patterns](docs/research-notes/projected-rings.md)

**[Symmetry and mixtures](docs/research-notes/README.md#symmetry-and-mixtures)**

- <a name="how-many-sites-reveal-a-mirror-image"></a>[How many sites reveal a mirror image?](docs/research-notes/symmetry-and-counting.md)
- <a name="two-ring-populations-agree-on-every-triple-four-draws-tell-them-apart"></a>[Two ring populations agree on every triple. Four draws tell them apart.](docs/research-notes/ring-populations.md)

**[Hidden signs and lattices](docs/research-notes/README.md#hidden-signs-and-lattices)**

- <a name="one-measurement-can-do-the-work-of-three"></a>[One measurement can do the work of three](docs/papers/matched-sign-probes.md)
- <a name="a-binary-counter-hiding-in-subset-sums"></a>[A binary counter hiding in subset sums](docs/research-notes/monophase-note.pdf)
- <a name="can-two-different-systems-give-every-answer-in-common"></a>[Can two different systems give every answer in common?](docs/research-notes/seven-note.pdf)
- <a name="the-same-four-readings-can-hide-8-12-or-16-signings"></a>[The same four readings can hide 8, 12 or 16 signings](docs/papers/three-sign-tables.md)
- <a name="what-can-512-identical-answers-hide"></a>[What can 512 identical answers hide?](docs/research-notes/join-note.pdf)

**[Spin and resonance](docs/research-notes/README.md#spin-and-resonance)**

- <a name="permutation-cycles-and-ground-state-symmetry-at-a-return-in-total-spin"></a>[Permutation cycles and ground-state symmetry at a return in total spin](docs/research-notes/spin-return.md) · [Full reconstruction theorem (v2, PDF)](docs/research-notes/spin-return-v2.pdf)
- <a name="when-the-singlet-returns-in-a-six-spin-magnet"></a>[When the singlet returns in a six-spin magnet](docs/research-notes/v6-reentry.md)
- <a name="four-loops-and-the-energy-variance-of-a-six-spin-singlet"></a>[Four loops and the energy variance of a six-spin singlet](docs/research-notes/v6-variance.md)
- <a name="what-is-real-about-resonance"></a>[What is real about resonance?](docs/research-notes/resonance.pdf)

</details>

<details>
<summary>More examples from molecular geometry and symmetry</summary>

| Question | Finding |
| --- | --- |
| [Can ring constraints count solutions to a logic problem?](docs/research-notes/symmetry-and-counting.md#when-a-stereochemical-comparison-counts-solutions) | Yes. Linked cyclohexane chair records encode exact cover while preserving the number of solutions. A 101-rung example has **927,372,692,193,078,999,176** solutions. |
| [Can two records allow the same assignments but different probabilities?](docs/research-notes/ring-populations.md#same-possible-words-different-probabilities) | Both records allow **16** E/Z patterns. Only one can give all 16 equal probability under independent choices. |
| [Can a label pattern hide its handedness?](RING_STATUS.md#isotope-patterns-on-cubane) | Any three of four isotope groups on a model cubane can match their mirror. All four together cannot. |
| [How many shapes can share one E/Z label?](docs/papers/alkene-whitehead-stereochemistry.md) | One labelled skeleton admits at least **49** distinguishable polygonal embeddings at fixed E and another **49** at fixed Z. The count grows without bound across the family. |
| [Can a cage have a hand if every ring is unknotted?](docs/papers/six-vertex-cage-colours.md) | Yes. The right site labels distinguish its mirror. A [complete motion test](docs/papers/six-vertex-subgraphs.md) covers all simple six-site graphs with straight bonds, variable lengths and angles, and no fixed local hands. |
| [Which bends can coexist in a ring?](docs/research-notes/puckering-note.pdf) | Near a strictly convex planar ring with fixed side lengths, a nonplanar pattern is possible exactly when the nonzero bend signs change at least **four times** around the ring. |
| [Can the same motion become chiral throughout?](RING_STATUS.md#ring-bends-at-fixed-bond-lengths) | Marking one carbon in a five-site model removes the symmetry that made an intermediate shape achiral. The coordinates along the path stay identical. |
| [Can we recover a sugar ring from its name?](RING_STATUS.md#cyclic-sugar-names-and-mirror-symmetry) | All **8,256** fully specified reciprocal O-linked aldohexopyranose pairs received distinct names. Both the project reader and OPSIN recovered each graph. |

</details>

## Try it yourself

With Python 3.11+ and the standard library, run this command from the repository root. It checks [a deposited 18-carbon ring](docs/research-notes/ring-shapes.md) against 256 configurations.

```sh
python3 -B tools/flexible_eighteen.py docs/papers/data/ring-flex/chemistry/eighteen.json
```

Under `shared`, look for `before_reflection` = **192** and `words` = **256**. Reflecting the ring supplies the missing 64 configurations. [View the coordinates and names](docs/papers/data/ring-flex/chemistry/molecules/)

<details>
<summary>Compare two nine-site populations</summary>

Compare the [two model populations](docs/research-notes/ring-populations.md) under a common rotation or reflection.

```sh
d=docs/papers/data/dihedral-populations/examples
python3 -B tools/stereo_orbit_law.py "$d/plus.txt" "$d/minus.txt"
```

The result includes `"first_difference": 4`. Replace `plus.txt` and `minus.txt` with `p.txt` and `q.txt` to see a pair that separates at **two** draws.

</details>

<details>
<summary>Try a Cahn–Ingold–Prelog (CIP) ligand comparison with RDKit</summary>

### Try a ligand comparison

Which direction around 1-octylcyclooctene has higher priority at the carbon bearing the octyl group? From the repository root, with Python and RDKit 2025.09.6, run

```sh
python3 -B tools/alkene_rule1a_reporter.py 'CCCCCCCCC1=CCCCCCC1' --bond 8 --end 8
```

Counting outward from that end, the paths first differ in **sphere 8**. The reader returns atom **15** as the higher-priority neighbour and writes a SMILES for an acyclic, single-bonded molecule whose tetrahedral assignment records the comparison. On the deposited ring-cis geometry, this endpoint choice gives **Z**. Entering from the other alkene carbon gives **E**. An explicit IUPAC ruling on this particular molecule remains open. [Source interpretation and geometry](docs/papers/octylcyclooctene-root-assignment.md) · [Reporter source](tools/alkene_rule1a_reporter.py)

The public census records both ends of the double bond in isotope-labelled derivatives of 226 hydrocarbon skeletons. Atomic number decided **332 of 452** comparisons. At the other **120**, symmetry exchanged the unlabelled carriers and direct isotope substitution distinguished them. Each row identifies the senior atom and how the decision was reached. [452 endpoint readings](docs/papers/data/alkene-endpoint-comparisons/tree.tsv) · [Replay](validation/ring-chronology/check_alkene_tree_reporters.py) · [Lean bound on direct isotope marks](TetraStereo/Combinatorics/AlkeneIsotopeCover.lean)

</details>

## Status

**Universal chemical correctness for rings remains open.** The [Cahn–Ingold–Prelog (CIP) evaluator](docs/ring-evaluator.md) still needs independent justification for some recursive priorities and auxiliary assignments. On a [13-atom spiro example](validation/ring-chronology/OriginMetricSpiro.lean), changing where duplicate-atom distance is measured flips the final carbon from R to S. [Full results and open problems](RING_STATUS.md)

<details>
<summary>Assumptions and coverage of the Lean proofs</summary>

### What is proved

**Ring geometry.** The [strip theorems](RING_STATUS.md#when-five-turns-cannot-coexist) cover a specified geometric model, including a size-dependent tolerance on local errors. The [bridge projection](RING_STATUS.md#three-bridges-sharing-two-caps) uses separate assumptions. Neither result establishes energy minima or experimental stability.

**Acyclic molecules.** For finite single-bond inputs of any size satisfying the formal charge, geometry and branch hypotheses, Lean proves the evaluator's outcome at every detected centre, including justified refusals. The theorem uses the evaluator's intermediate auxiliary descriptors. [Domain definition](TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeDomain.lean) · [Whole-report theorem](TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeCorrectness.lean)

**Tetrahedral rings.** For the public `ringMolecularReportFromRaw?` entry point, Lean traces each requested reading through its ligand comparisons and recursive auxiliary assignments. The evaluator completes ordinary hydrogens, supplies selected pyramidal frames, and requires all admitted placements of unplaced P–H bonds to agree on the whole report. An agreed refusal is a result for that site. Conflicting placement reports cause the request to fail. [Public API and admission conditions](docs/ring-evaluator.md) · [Report theorem](TetraStereo/Engine/RingHydrogenReport.lean)

For every admitted pair of ligand directions in the formalized constitutional comparison, rebuilding the priorities with zero mass at each ring duplicate preserves the result, including ties. The Rule 1b distance convention for rerooted auxiliaries can affect the final descriptor. Establishing universal chemical correctness requires independent justification of the recursive priorities and when auxiliary assignments become available. [Rule 2 theorem and Rule 1b witness](RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question) · [Remaining chemical obligations](RING_STATUS.md#domain-and-remaining-work)

</details>

<details>
<summary>How we test whether an encoding loses stereochemistry</summary>

### When does an encoding preserve a configuration?

**Two realizations have the same configuration in a chosen motion model if one can move continuously to the other after a single permitted relabelling of the whole molecule.** For a constitution <i>G</i>, let <i>X</i><sub>G</sub> be the space of allowed labelled geometries.

> **𝒞(G) = π₀(X<sub>G</sub>) / Aut<sub>allowed</sub>(G)**

Here π₀ groups geometries joined by an allowed motion. The quotient identifies groups related by a permitted exchange of atoms. Each exchange must preserve the chemical labels and the motion constraints.

Both parts matter. A ring cannot pass from a knotted embedding to an unknotted one while its strands stay disjoint. In a rigid tetrahedral model of dichlorofluoromethane, exchanging the two indistinguishable chlorines identifies the mirror drawings. Use ³⁵Cl at one site and ³⁷Cl at the other, and the drawings have distinct configurations. RDKit reads them as **R** and **S**. [Examples and replay](RING_STATUS.md#testing-an-encoding-against-allowed-motions)

**This gives an exact test for information loss.** On a fixed finite constitution, compare “same configuration” with “same code.” A disagreement gives two geometries that the encoding incorrectly merges or separates. When the model, relabellings and code equality have effective descriptions by real polynomial constraints with algebraic coefficients, this question is decidable over **every allowed realization**, with no bound on ring count. Lean proves the connectivity and relabelling step. The general decision argument uses classical real algebraic geometry. Choosing which motions preserve configuration is the chemical input. [Argument and scope](RING_STATUS.md#testing-an-encoding-against-allowed-motions) · [Lean proof](TetraStereo/Combinatorics/ConfigurationSpaceCells.lean) · [Basu, Pollack and Roy](https://doi.org/10.1007/3-540-33099-2)

A five-ring example shows why the choice of what to encode matters. Observing opposite hands at **adjacent** junctions or at **nonadjacent** junctions records different site information. Both observations allow exactly the same six completed stereoisomers in the local-frame model. A code for possible completions can therefore merge these records. A code for the observed sites must distinguish them. [Five-ring derivation and replay](RING_STATUS.md#testing-an-encoding-against-allowed-motions)

</details>

## Use, verify and contribute

- **Run the evaluator.** Follow the [request and replay guide](docs/ring-evaluator.md) or inspect the [public API](TetraStereo/Engine/PublicAPI.lean).
- **For AI agents.** The [plain-text research guide](https://raw.githubusercontent.com/graviterra/mathematics/main/catalogue/llms.txt) links to manuscripts, evidence records and machine-readable indexes.

- **Find Lean sources.** The [JSON module inventory](source-modules.json) lists import names under `modules`. For example, `TetraStereo.Combinatorics.HexagonResults` maps to [TetraStereo/Combinatorics/HexagonResults.lean](TetraStereo/Combinatorics/HexagonResults.lean). The inventory lists source modules, including those outside the umbrella import. For proof checking, follow the [bounded build instructions](BUILDING.md) with the pinned toolchain.
- **Report a discrepancy.** Include the molecule, its geometry or configuration, and the first comparison where your reasoning differs. [Contribution guide](CONTRIBUTING.md) · [Open an issue](https://github.com/graviterra/stereolib/issues/new/choose)

From the repository root with Python 3.11+ and Git, run the source, import and link checks, then the unit tests.

```sh
python3 -B tools/check_source_tree.py
python3 -B -m unittest discover -s tests
```

## Citation and license

If you use the software, please cite Stereolib. For a specific result, also credit the paper or research note under its own title and author list. A proof citation should name the Lean declaration and a replay citation should identify the package and its checksum.

> Reale, M. (2026). *Stereolib: Machine-checked stereochemistry in Lean* (5170d33) [Computer software]. Graviterra. [Source snapshot, 15 December 2026](https://github.com/graviterra/stereolib/tree/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a).

GitHub’s **Cite this repository** button uses [CITATION.cff](CITATION.cff). For a different revision, use the commit and date from your checkout.

<details>
<summary>BibTeX and an example proof citation</summary>

```bibtex
@misc{reale2026stereolib,
  author       = {Reale, M.},
  title        = {{Stereolib}: Machine-checked stereochemistry in {Lean}},
  year         = {2026},
  howpublished = {Graviterra, computer software},
  note         = {Commit 5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a},
  url          = {https://github.com/graviterra/stereolib/tree/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a}
}
```

For example, a reference to the [atomic reconstruction theorem](https://github.com/graviterra/stereolib/blob/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L182) can name `TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial.atom_readout` and link to its [model assumptions](https://github.com/graviterra/stereolib/blob/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a/docs/research-notes/geometry/modes/README.md#reconstructing-a-ring-from-216-points).

</details>

Stereolib is distributed under the [Apache License 2.0](LICENSE). Retain applicable notices and follow any separate terms for third-party materials. The citation request is an academic courtesy. It adds no license condition.

M. Reale, Ph.D., directs the work at [Graviterra](https://www.graviterra.org/). Development and algorithm design are AI-assisted.
