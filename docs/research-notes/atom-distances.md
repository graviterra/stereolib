# What a distance says about stereochemistry

[**Reveal the seventh digit**](https://www.graviterra.org/stereolib#sl-distance) · [Research note (PDF)](atom-note.pdf) · [Standalone replay (ZIP)](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/atom-distances.zip)

Consider nine rings in a chain. Each neighbouring pair shares one carbon atom, giving eight junctions. Two models have identical heavy-atom bond lengths and bond angles. Three junctions change hand. How much of that change reaches the ends of the chain?

| Model | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | Distance between terminal carbons |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A | **S** | S | R | S | **S** | R | **S** | S | 13.820749**0**4056 Å |
| B | **R** | S | R | S | **R** | R | **R** | S | 13.820749**1**9831 Å |

Both readings round to **13.820749 Å** at six decimal places. At seven they round to **13.8207490** and **13.8207492**. The gap is about 0.000000158 Å. These digits describe a calculation on synthetic coordinates. They make no assumption about experimental precision.

[Inspect the two structures](../papers/data/atom-distances/spiro/chain-8-closest.sdf) · [Exact squared distances](../papers/data/atom-distances/reports/spiro.json) · [Starting coordinates](../papers/data/atom-distances/spiro/chain-8.json)

## What does one distance reveal?

Fix the lengths and angles between heavy atoms. Each five-membered ring is then rigid in this model, as is each junction with its four neighbours. The pieces meet along triangles. A reflection in a shared triangle changes how the pieces fit while preserving those local measurements. With eight junctions there are 16 such choices. The **65,536** resulting shapes give 65,536 different end-to-end distances. We count labelled shapes up to rigid motion and reflection, so no distance can tell a shape from its mirror.

| Rings | Junctions | Distinct exact distances | Shapes passing the 2.9 Å screen |
| ---: | ---: | ---: | ---: |
| 3 | 2 | 16 | 8 |
| 6 | 5 | 1,024 | 984 |
| 9 | 8 | 65,536 | 8,156 |
| 13 | 12 | 16,777,216 | Unscreened |

For the largest example, the program computed squared distances modulo two primes. Every pair of residues was distinct, which rules out any exact equality. This check gives no lower bound on a usable measurement gap.

The illustrative screen requires every pair of heavy atoms at least three bonds apart to be at least 2.9 Å apart. The opening pair has the closest readings among the 8,156 survivors. Raising the threshold to 3.0 Å eliminates every shape of this nine-ring model. The counts describe a geometric model and do not establish stability or a number of isolable compounds.

**The two-letter control matters.** In the [three-ring pair](../papers/data/atom-distances/spiro/chain-2-closest.sdf), both junction words are SR, even though the terminal distances differ. Recovering the whole shape can require more information than recovering the relative hands. A separate construction for a chain of *m* junctions with bounded diameter makes this quantitative. The best achievable minimum gap scales as 2<sup>−m</sup> for relative junction signs and 4<sup>−m</sup> for the full shape. The construction permits arbitrarily close atoms.

For a generic tree of rigid pieces meeting along distinct triangles under the note’s hypotheses, an atom pair reads the reflection choices along the path between its pieces. Trim the tree to the links needed for the question. If that subtree has edges and *L* leaves, the minimum number of ordinary distances is *L*/2 rounded up. The [branching example](../papers/data/atom-distances/examples/branch.json) needs two. The [independent enumeration](../papers/data/atom-distances/reports/branch.json) covered 1,442 trees and 43,615 subsets of their edges.

## Why does closing a sugar chain change the answer?

Here a [single labelled view](all-views.md), bond lengths and angles are supplied. In a generic open seven-unit sugar chain, each of 35 marked sites can reverse hand independently by a sequence of reflections. Closing the cycle ties 14 of those sites together. That leaves 22 independent reversals, reducing the number of reachable sign patterns by a factor of **8,192**. The comparison is between two graphs. A sequence may change the viewing direction at each step.

When we choose ordinary atom pairs **before seeing the view**, the following minima suffice for every viewing direction on the specified inputs. A distance gives a number. The binary readings in the [single-view study](all-views.md) answer a different question.

| Model | Relative hands | Heavy-atom shape | Shape with all hydrogens labelled |
| --- | ---: | ---: | ---: |
| β-Cyclodextrin host, 7 residues | 11 | 14 | Untested |
| Open chain, 7 residues | 12 | 15 | 27 |
| Linear and branched models, 12 residues | 19 | 25 | 44 |

The [sugar study](../papers/data/atom-distances/reports/sugars.json) checked both hydrogen conventions for 17,565 small networks and tested 20 coordinate inputs. Across five synthetic glucans, [275 single-site changes](../papers/data/atom-distances/reports/turns.json) required one reflection in 175 cases and two in 100 cases. RDKit 2025.09.6 and 2026.09.3 each recovered the predicted single R/S change in all 275 records.

## What Lean verifies

The seven modules below contain 68 `assert_kernel_only` checks. The [written proof](atom-note.pdf) supplies the geometric and chemical reductions, precision bounds and counting arguments. The [coordinate checks](../../validation/ring-chronology/check_spiro_distances.py) are separate computations. Universal IUPAC correctness remains open.

| Lean source | Subject | Checks |
| --- | --- | ---: |
| [ProjectedPairs](../../TetraStereo/Combinatorics/ProjectedPairs.lean) | Pairs of compatible depth reconstructions | 9 |
| [SquareAugmentation](../../TetraStereo/Combinatorics/SquareAugmentation.lean) | Completing the graph of distances from bonds and angles | 11 |
| [ProjectedHands](../../TetraStereo/Combinatorics/ProjectedHands.lean) | When two marked groups can change relative hand | 10 |
| [HandParity](../../TetraStereo/Combinatorics/HandParity.lean) | Generating reversals and testing sign products | 12 |
| [HandSeparations](../../TetraStereo/Combinatorics/HandSeparations.lean) | Small vertex cuts and invariant products | 7 |
| [SpiroDigits](../../TetraStereo/Combinatorics/SpiroDigits.lean) | Prefix signs, the uniform signed grid and integer recurrence | 14 |
| [ReflectionWord](../../TetraStereo/Combinatorics/ReflectionWord.lean) | Distinct ordered products under a factor variation hypothesis | 5 |

## Try it from the repository

These four commands use the Python standard library. The [standalone ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/atom-distances.zip) also includes the original inputs, SDF files, checksums, focused Lean logs, note source and instructions for the molecular replays.

```sh
d=docs/papers/data/atom-distances
python3 -B tools/clique_tree_distances.py "$d/examples/branch.json"
python3 -B tools/atom_distance_panels.py "$d/examples/directions/chair.json"
python3 -B tools/hand_distance_panels.py "$d/spiro/chain-2.json" --product 1 2
python3 -B tools/hand_reorientations.py "$d/spiro/chain-2.json" --flip 1
```
