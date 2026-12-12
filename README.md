# Stereolib

Stereolib studies how molecular structure and geometry determine stereochemical descriptors, and how much of a ring structure those descriptors let you recover. The project combines Lean 4 proofs of Cahn–Ingold–Prelog (CIP) assignment procedures with molecular coordinates, executable comparisons and tests of stereochemical identifiers.

## Status

**As of December 12, 2026, chemical correctness for every ring in the intended IUPAC domain remains open.** The project has a whole-report proof for a restricted acyclic domain, a recursive characterization of the public tetrahedral ring evaluator, and complete geometric classifications for specific ring models.

| Question | Current result |
| --- | --- |
| Which descriptor assignments does Lean establish? | For admitted acyclic single-bond molecules, Lean proves the complete report, including justified refusals. For tetrahedral rings, Lean characterizes the letters, casing and refusals produced by the implemented priorities. On a 13-atom spiro example, changing where duplicate-atom distance is measured flips the final carbon from R to S. The chemical justification for that choice remains open. [Evaluator scope](#what-is-proved) · [Spiro replay](validation/ring-chronology/OriginMetricSpiro.lean) |
| When can an encoding be checked for information loss? | For a fixed finite constitution, if the allowed geometries, relabellings and code equality are effectively described by real polynomial constraints with algebraic coefficients, equivalence can be tested across every allowed realization and parameter value. Lean proves the connectivity and relabelling reduction. The general decision argument uses classical real algebraic geometry. [Decision argument and assumptions](RING_STATUS.md#testing-an-encoding-against-allowed-motions) |
| Which ring motions are classified? | There is a complete straight-edge motion test for every simple graph on six labelled sites when lengths and angles may vary and no local hands are imposed. With side lengths fixed instead, a separate theorem gives every bend-sign pattern attainable near a strictly convex planar ring of any size, including prescribed zero bends. [Six-site classification](docs/papers/six-vertex-subgraphs.md) · [Fixed-length theorem and checks](RING_STATUS.md#ring-bends-at-fixed-bond-lengths) |
| Can isotope placement change the chirality of a motion? | In a triangulated five-carbon model, every path from an unmarked chiral shape to its mirror crosses an achiral shape. Marking one outer carbon keeps the exhibited path chiral throughout, with identical coordinates at every point. [Symbolic verification](validation/ring-chronology/check_puckering_mirror_motion.py) |
| Can a name recover the ring structure? | In the family of reciprocal O-linked aldohexopyranose pairs, all **8,256** fully specified stereochemical graphs have distinct generated names. The project reader and OPSIN recovered each graph. [Naming method and evidence](RING_STATUS.md#cyclic-sugar-names-and-mirror-symmetry) |
| What do the molecular replays establish? | On 36 spiro constitutions, 3,131 full and partial drawings gave 471 distinct records of observed sites and hands but only 470 distinct sets of possible completions. In a separate 621-record cage study, all 621 observations could be recovered from the original Standard InChIs, including 117 that the ordinary InChI-to-SMILES conversion failed to preserve with RDKit 2025.09.6 and newer stereo perception. [Spiro replay](validation/ring-chronology/check_spiro_canonical_orbits.py) · [Cage conversion study](docs/papers/partial-ring-stereochemistry.md) |

## When do isotope labels make a cage chiral?

In a rigid model of cubane with eight five-carbon arms, **ten ¹³C labels together distinguish the cage from its mirror**. Group the labels by their distance along the arms. Removing any one of the four groups restores a mirror symmetry. Every three groups can be matched to the mirror, but each match needs a different exchange of sites. With all four present, no single exchange works for the whole cage. [Isotope patterns and structures](RING_STATUS.md#isotope-patterns-on-cubane) · [Lean proof](TetraStereo/Combinatorics/RigidCubaneRegistration.lean)

## When does an encoding preserve a configuration?

**Two realizations have the same configuration in a chosen motion model if one can move continuously to the other after a single permitted relabelling of the whole molecule.** For a constitution <i>G</i>, let <i>X</i><sub>G</sub> be the space of allowed labelled geometries.

> **𝒞(G) = π₀(X<sub>G</sub>) / Aut<sub>allowed</sub>(G)**

Here π₀ groups geometries joined by an allowed motion. The quotient identifies groups related by a permitted exchange of atoms. Each exchange must preserve the chemical labels and the motion constraints.

Both parts matter. A ring cannot pass from a knotted embedding to an unknotted one while its strands stay disjoint. In a rigid tetrahedral model of dichlorofluoromethane, exchanging the two indistinguishable chlorines identifies the mirror drawings. Use ³⁵Cl at one site and ³⁷Cl at the other, and the drawings have distinct configurations. RDKit reads them as **R** and **S**. [Examples and replay](RING_STATUS.md#testing-an-encoding-against-allowed-motions)

**This gives an exact test for information loss.** On a fixed finite constitution, compare “same configuration” with “same code.” A disagreement gives two geometries that the encoding incorrectly merges or separates. When the model, relabellings and code equality have effective descriptions by real polynomial constraints with algebraic coefficients, this question is decidable over **every allowed realization**, with no bound on ring count. Lean proves the connectivity and relabelling step. The general decision argument uses classical real algebraic geometry. Choosing which motions preserve configuration is the chemical input. [Argument and scope](RING_STATUS.md#testing-an-encoding-against-allowed-motions) · [Lean proof](TetraStereo/Combinatorics/ConfigurationSpaceCells.lean) · [Basu, Pollack and Roy](https://doi.org/10.1007/3-540-33099-2)

A five-ring example shows why the choice of what to encode matters. Observing opposite hands at **adjacent** junctions or at **nonadjacent** junctions records different site information. Both observations allow exactly the same six completed stereoisomers in the local-frame model. A code for possible completions can therefore merge these records. A code for the observed sites must distinguish them. [Five-ring derivation and replay](RING_STATUS.md#testing-an-encoding-against-allowed-motions)

## Which bends can coexist in a ring?

Start with a strictly convex planar ring and keep every bond length fixed. Give each consecutive group of four atoms a sign according to which side of the first three atoms the fourth occupies, with zero for coplanarity. **A nonplanar pattern occurs arbitrarily close to the starting ring exactly when its nonzero signs change at least four times around the ring.** Count the last-to-first transition. Every prescribed zero can stay exactly zero. For a six-membered ring with no zero bends, that admits **32 of the 64** possible sign patterns. [Proof, fixed-length example and replay](RING_STATUS.md#ring-bends-at-fixed-bond-lengths)

A separate five-carbon model shows what one isotope changes. With five perimeter bonds and two diagonals held at fixed lengths, every path from a chiral shape to its mirror passes through an achiral shape. Mark one of the two exchangeable outer carbons with an isotope and the **same path, at exactly the same coordinates**, stays chiral throughout. The mark removes the exchange that once superimposed the intermediate shape on its mirror. [Exact motion and symmetry check](validation/ring-chronology/check_puckering_mirror_motion.py)

## Predicting isotope placement before synthesis

**In a computed C₂₄H₄₀ cage, placing one ¹³C at either of two constitutionally equivalent carbon sites gives E at one site and Z at the other.** All 64 atomic coordinates stay fixed. Even with the isotope retained, the labelled products have identical connectivity. The fixed geometry makes the two sites diastereotopic. [Molecular graph, coordinates and assignments](docs/papers/crosslinked-alkene-equal-arrivals.md)

![The four paths around the alkene cage. Labelling one of two neighbouring methylenes switches which alkene attachments have priority.](docs/papers/data/crosslinked-alkene/balanced-sites.svg)

The same calculation makes a prediction for other cages. With alternating 11-bond and 3-bond paths and the specified alkene geometry, moving one label along positions 4, 5, 6 and 7 of a long path gives **E, Z, Z, E**. RDKit reproduced that sequence outside the original sweep. Lean checks the interval arithmetic behind the prediction, and the report derives the molecular priority rule. Synthesis and the lifetime of the modelled configurations remain open. [Placement rule and evidence](docs/papers/crosslinked-alkene-equal-arrivals.md) · [Lean proof](validation/ring-chronology/CrosslinkedSpanWidth.lean) · [Molecular replay](validation/ring-chronology/check_crosslinked_span_widths.py)

## Try a ligand comparison

Which direction around 1-octylcyclooctene has higher priority at the carbon bearing the octyl group? From the repository root, with Python and RDKit 2025.09.6, run

```sh
python3 tools/alkene_rule1a_reporter.py 'CCCCCCCCC1=CCCCCCC1' --bond 8 --end 8
```

Counting outward from that end, the paths first differ in **sphere 8**. The reader returns atom **15** as the higher-priority neighbour and writes a SMILES for an acyclic, single-bonded molecule whose tetrahedral assignment records the comparison. On the deposited ring-cis geometry, this endpoint choice gives **Z**. Entering from the other alkene carbon gives **E**. An explicit IUPAC ruling on this particular molecule remains open. [Source interpretation and geometry](docs/papers/octylcyclooctene-root-assignment.md) · [Reporter source](tools/alkene_rule1a_reporter.py)

The public census records both ends of the double bond in isotope-labelled derivatives of 226 hydrocarbon skeletons. Atomic number decided **332 of 452** comparisons. At the other **120**, symmetry exchanged the unlabelled carriers and direct isotope substitution distinguished them. Each row identifies the senior atom and how the decision was reached. [452 endpoint readings](docs/papers/data/alkene-endpoint-comparisons/tree.tsv) · [Replay](validation/ring-chronology/check_alkene_tree_reporters.py) · [Lean bound on direct isotope marks](TetraStereo/Combinatorics/AlkeneIsotopeCover.lean)

## What can a descriptor or identifier leave unresolved?

| Question | Result and evidence |
| --- | --- |
| Can one fixed tetrahedral hand give every descriptor outcome? | In pentachlorocyclopentane, hold two sites fixed and change the other three. The first site can read R, S, r, s, or unassigned. The eight completions are small enough to inspect individually. [Assignments and replay](docs/papers/five-descriptors-at-one-ring-carbon.md) |
| Do the six child descriptors at a branched alkene determine E/Z? | Two computed structures have the same six child descriptors. The configuration at the fork leading to those children changes which arm has priority, giving E in one structure and Z in the other. [Coordinates, comparisons and replay](RING_STATUS.md#when-six-child-descriptors-give-opposite-alkene-assignments) |
| Can rewriting the same configured molecule change a software assignment? | For one isotope-labelled tetrahedral carbon, pinned Centres 1.0 assigns R to 12 equivalent SMILES and S to the other 12. RDKit 2025.09.6 assigns S to all 24. Three ligand comparisons reveal a strict priority cycle. [Molecule, readings and explanation](RING_STATUS.md#when-isotope-comparisons-give-a-cycle) |
| Can a structure conversion erase what a partial observation rules out? | Two records for a C₄₆H₇₆ cage each permit 20 of 40 complete configurations. Their sets are disjoint, yet ordinary RDKit 2025.09.6 InChI-to-SMILES conversion with newer stereo perception gives the same string. The recovery tool preserved all 621 tested observations through a round trip, including unspecified sites. [Two records](docs/papers/data/alkene-theta/partial-exchange.tsv) · [Method and controls](docs/papers/partial-ring-stereochemistry.md) |
| How many ring embeddings can share one E/Z assignment? | The number grows without bound in an explicit polygonal family. One isotope-labelled C₆₄H₁₂₄ skeleton has at least 49 distinguishable embeddings at fixed E and 49 at fixed Z. Experimental persistence is open. [Construction, computed structures and ring diagrams](docs/papers/alkene-whitehead-stereochemistry.md) |
| Can a cage have a hand when every ring is unknotted? | A six-site cage and its mirror can be distinguished by labelling the right sites. A complete straight-edge motion test covers every simple graph on six labelled vertices with variable bond lengths and angles and no imposed local stereochemical constraints. The exact replay checks 486,720 graph and point-order combinations. [Cage coordinates](docs/papers/six-vertex-cage-colours.md) · [Classification and replay](docs/papers/six-vertex-subgraphs.md) |
| What changes when local hands must stay fixed during motion? | For a three-ring diether, 48 deposited structures give exactly 36 configurations with straight bonds and four preserved stereocentre hands. Including their reflections gives 46 configurations, comprising six achiral forms and twenty enantiomer pairs. [Motion, proof and coordinates](docs/papers/straight-bond-ring-configurations.md) |
| Can different database structures have the same computed systematic name? | Four pairs of distinct PubChem glycans share names verbatim. In one pair, all 457 characters agree although the terminal mannose anomers differ. [Structure records, sequence comparisons and reproduction](docs/papers/glycan-name-collisions/README.md) |

## What is proved

**Acyclic molecules.** For finite single-bond inputs of any size satisfying the formal charge, geometry and branch hypotheses, Lean proves the evaluator's outcome at every detected centre, including justified refusals. The theorem uses the evaluator's intermediate auxiliary descriptors. [Domain definition](TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeDomain.lean) · [Whole-report theorem](TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeCorrectness.lean)

**Tetrahedral rings.** For the public `ringMolecularReportFromRaw?` entry point, Lean traces each requested reading through its ligand comparisons and recursive auxiliary assignments. The evaluator completes ordinary hydrogens, supplies selected pyramidal frames, and requires all admitted placements of unplaced P–H bonds to agree on the whole report. An agreed refusal is a result for that site. Conflicting placement reports cause the request to fail. [Public API and admission conditions](docs/ring-evaluator.md) · [Report theorem](TetraStereo/Engine/RingHydrogenReport.lean)

For every admitted pair of ligand directions in the formalized constitutional comparison, rebuilding the priorities with zero mass at each ring duplicate preserves the result, including ties. The Rule 1b distance convention for rerooted auxiliaries can affect the final descriptor. Establishing universal chemical correctness requires independent justification of the recursive priorities and when auxiliary assignments become available. [Rule 2 theorem and Rule 1b witness](RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question) · [Remaining chemical obligations](RING_STATUS.md#domain-and-remaining-work)

## Use, verify and contribute

- **Run or inspect an evaluator.** Start with the request and replay guide, or go directly to the Lean entry points. [Evaluator guide](docs/ring-evaluator.md) · [Public API](TetraStereo/Engine/PublicAPI.lean)
- **Verify a checkout.** Run the two commands below from the repository root with Python 3.11+ and Git. They check the source inventory, imports, document links and unit tests. For a Lean proof, use the bounded single-module workflow with the pinned toolchain. [Build instructions](BUILDING.md) · [Module inventory](source-modules.json)
- **Review a chemical claim.** A molecule, its geometry or configuration, and the first comparison where your reasoning differs are enough to open a discussion. [Contribution guide](CONTRIBUTING.md) · [Open an issue](https://github.com/graviterra/stereolib/issues/new/choose)

```sh
python3 -B tools/check_source_tree.py
python3 -B -m unittest discover -s tests
```

Directed by M. Reale, Ph.D. Development and algorithm design are AI-assisted. Cite the exact commit used for a calculation or proof. [Citation](CITATION.cff) · [Apache 2.0 license](LICENSE) · [Graviterra](https://www.graviterra.org/)
