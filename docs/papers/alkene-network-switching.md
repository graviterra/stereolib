# Four configurations of one hydrocarbon cage

Four computed C₄₆H₇₆ structures have the same connectivity and the same four bridgehead configurations. They differ in the arrangement of three C=C bonds. With legacy stereo perception, RDKit 2025.09.6 produces one unlabelled canonical isomeric SMILES for all four. With newer perception, the four deposited structures give four distinct strings and all four reproduce their original full Standard InChIs. A separate collision persists for [two partially specified records](partial-ring-stereochemistry.md). Each survives unconstrained GFN2-xTB optimization as a local minimum. Putting one ¹³C at each of two bridgeheads makes all three alkene arrangements readable from ordinary isotope-resolved SMILES. [Coordinate files](data/alkene-theta/) · [Reader](../../tools/theta_alkene_stereo.py)

![Three alkene spokes A, B and C. Each left alkene carbon connects to both left bridgeheads, and each right alkene carbon to both right bridgeheads.](data/alkene-theta/paired-hubs.svg)

*Each curved line is a saturated carbon path. The two left arms have equal length at a given alkene, with three, four and five bonds at A, B and C respectively. The right arms all have four bonds. Each bridgehead also carries one hydrogen. Colours identify the two bridgeheads on a side.*

## Two independent comparisons predict a third

Across each alkene, follow the two carriers that lie on the same side of the double bond. Number the bridgeheads on each side 0 and 1. Record a 0 if this matching connects like-numbered bridgeheads and a 1 if it exchanges the numbers. Exchanging the numbers on one side complements all three bits. Exchanging them on both sides leaves the three bits unchanged.

For a circuit through A and B, start at one left bridgehead, trace the same-side matching across A, then return across B from the right bridgehead reached. The walk returns to its starting bridgehead if the two bits agree. Call this *uncrossed*. Otherwise it returns to the other left bridgehead. Call this *crossed*. The result is independent of numbering. The same construction works for B–C and C–A.

| Representative frame word A,B,C | A–B | B–C | C–A |
|---|---|---|---|
| 000 | Uncrossed | Uncrossed | Uncrossed |
| 001 | Uncrossed | Crossed | Crossed |
| 010 | Crossed | Crossed | Uncrossed |
| 011 | Crossed | Uncrossed | Crossed |

Any two columns determine the third. Each spoke is used twice when the three circuits are taken together, so the number of crossed circuits is even. All four allowed rows have coordinate witnesses. One crossed circuit alone, or three together, is impossible for this matching rule.

Marshall and Lewellyn isolated the two geometries of their doubly bridged alkene and pointed out the E/Z naming difficulty in footnote 8. Our previous analysis followed the matching around a single cycle of alkenes, including the type of triene characterized by McMurry and colleagues. The present cage branches at the bridgeheads. This permits overlapping circuits with an experimentally testable relationship between their isotope-resolved descriptors. The branched C₄₆ compound is a computational design. [Marshall and Lewellyn, *JACS* (1977), footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) · [McMurry et al., *JACS* (1986)](https://doi.org/10.1021/ja00271a023) · [Single-cycle result](alkene-circuit-parity.md)

## What bridgehead stereochemistry adds

Each of the four bridgeheads has three constitutionally distinct arms and hydrogen. Whether the two bridgeheads on a side can exchange depends on their local tetrahedral configurations. Order the neighbors A, B, C, H and record the local tetrahedral hand. An exchange on that side preserves its configured pair precisely when the two hands agree. In the four deposited models the hands agree within each pair, with opposite signs on the two sides. The four rows above are therefore four distinct configurations with all bridgeheads fixed. Both pairs can be exchanged simultaneously while preserving every local frame. This interchanges the two carriers at every alkene end. RDKit assigns no individual alkene CIP code to these unlabelled coordinate inputs, including in a separate check with the three alkene frames explicitly supplied.

Including every possible bridgehead hand gives **40 configurations** in the model of three alkene frames and four oriented tetrahedra. There are 128 indexed assignments and four carbon-graph permutations. The identity fixes all 128. Either one-sided exchange reverses the three alkene bits and fixes none. The simultaneous exchange fixes 32 assignments, giving (128 + 32)/4 = 40 orbits. Reflection reverses the four tetrahedral hands and preserves the three frame bits. Eight of the 40 are equivalent to their reflected assignments. The other 32 form 16 enantiomeric pairs at this level of description. Lean kernel-checks both counts. Possible additional stereochemistry from a locked chain conformation is outside this count. [Formal count](../../validation/ring-chronology/AlkeneNetworkSwitching.lean)

## The rule for a network

Represent a pair of interchangeable subunits by a vertex and an alkene joining two pairs by an edge. The molecular assumption is that each subunit exchange can be performed independently on the underlying constitution and exchanges the two carriers at every incident alkene. Reading the same-side matchings gives a signed graph. Vertex switches and classification by cycle signs are established results in graph theory. The application here identifies the molecular exchanges, determines which survive the tetrahedral configurations, and gives an isotope measurement for the resulting invariants. [Zaslavsky, *Signed graphs*, §3 (1982)](https://doi.org/10.1016/0166-218X(82)90033-6)

On a connected network with chemically distinguishable edges, choose a spanning tree and number the copies successively so that every tree edge reads 0. Each remaining edge then reads the parity of its circuit with the tree. These **E − V + 1** bits vary independently in the frame model. When a pair has two different local hands in a specified order, that vertex is fixed against exchange. With *p* ≥ 1 such vertices, choose one as the reference. The parities on open paths to the other *p* − 1 fixed vertices are now measurable as well. There are **E − V + p** independent bits for fixed local hands. Lean constructs the required exchanges from root-path readings and proves that the closed comparisons, together with those open-path comparisons, are sufficient and necessary. The proof applies to parallel edges as well as single edges. [Network and fixed-vertex theorems](../../validation/ring-chronology/AlkeneNetworkSwitching.lean)

If the molecule can permute the edges, symmetry can merge readings. We checked this on complete carbon graphs using their actual bond-preserving permutations. A three-spoke cage with identical arm lengths gives two frame classes. A six-alkene construction joining every pair of four vertices gives eight when the six edges are distinguished by length, and three when all edges are equivalent. These counts concern alkene frames before assigning bridgehead hands. [Automorphism replay](../../validation/ring-chronology/check_alkene_network_switching.py)

## Recovering the configuration from text

Place one ¹³C on one left bridgehead and one on one right bridgehead. At each alkene end the two constitutionally equivalent arms are unbranched for the same distance. The first isotope difference occurs at their own bridgeheads, before either ligand can continue down another arm. The marked bridgehead's arm is therefore senior. Across all three bonds, E now means the two marked arms are opposite and Z means they are on the same side. Moving either mark to its twin complements all three letters. Moving both restores the original letters. With only one marked bridgehead, the other side retains its isotope tie. Two labels are the minimum for resolving every end by isotope alone under this bridgehead-labelling scheme. The repository comparator checks all six end rankings in four labelling conditions, from both fresh and partner-entered histories. [IUPAC Sequence Rule 2](https://iupac.qmul.ac.uk/BlueBook/P9.html#9203) · [Molecular comparator replay](../../validation/ring-chronology/AlkeneNetworkSwitching.lean)

**Which bridgeheads need a label in a larger network?** With freely exchangeable pairs and distinguishable edges, a label on one copy of every vertex lying on a cycle suffices to recover every parent cycle signature. It is also necessary under the protocol that observes only E/Z bonds strictly ranked by these labels. An unmarked vertex on a cycle leaves an incident cycle edge unread. Flipping just that edge preserves all readings and reverses the cycle. Conversely, once all cycle edges can be read, omitted bridges contribute no cycle signature.

More precisely, let *H* contain the observed edges and let β denote cycle rank, summed over components. A partial E/Z reading leaves exactly 2^(β(*G*) − β(*H*)) parent classes compatible with it in the indexed frame model. To see this, extend a spanning forest of *H* to a spanning tree of *G*. The reading fixes the fundamental cycles internal to *H*. The other nontree edge bits remain free. On the six-edge, four-vertex example, marking any two vertices reads one bond and leaves all eight parent classes possible. Marking three reads a triangle and leaves four. Marking all four selects one. We checked every marking subset and every indexed frame word in that example. [Partial-label replay](../../validation/ring-chronology/check_alkene_network_switching.py)

The reader uses both the E/Z letters and the four tetrahedral tags in the labelled SMILES. The isotope sites specify the choice of reference on each side, so the reader can return the parent configuration without coordinates. It also reads the original SDF directly from the projected alkene carrier positions and signed bridgehead volumes. Across all 128 indexed assignments, unlabelled serialization with legacy perception produced 16 canonical isomeric SMILES. All **512** labelled SMILES round trips (four choices of the two marks per assignment) recovered the corresponding one of the 40 configurations. The encoded string describes a doubly labelled tracer molecule. These local hand signs and frame words are research identifiers. [Reader and writer](../../tools/theta_alkene_stereo.py) · [Exhaustive tests](../../validation/ring-chronology/check_alkene_network_switching.py)

## What the four computed structures establish

With legacy stereo perception, RDKit writes this canonical isomeric SMILES for each of the four unlabelled structures.

```text
C1CC[C@H]2CCCC3=C4CCC[C@H]5CCCC6=C(C1)CCCC[C@@H](CCC3)CCC(=C(CCC5)CCC[C@H](CCC6)CCC4)CC2
```

| Frame word | Force-field starting SDF | Optimized coordinates | Direct Standard InChIKey | Lowest vibrational frequency (cm⁻¹) | Relative electronic energy (kcal/mol) |
|---|---|---|---|---:|---:|
| 000 | [SDF](data/alkene-theta/000.sdf) | [XYZ](data/alkene-theta/000.xyz) | `HRBADUQETDAUNC-CKFZIKOOSA-N` | [48.54](data/alkene-theta/000.vibspectrum) | 0.0 |
| 001 | [SDF](data/alkene-theta/001.sdf) | [XYZ](data/alkene-theta/001.xyz) | `HRBADUQETDAUNC-KLJGXQDTSA-N` | [75.49](data/alkene-theta/001.vibspectrum) | 179.5 |
| 010 | [SDF](data/alkene-theta/010.sdf) | [XYZ](data/alkene-theta/010.xyz) | `HRBADUQETDAUNC-BVFWMAEUSA-N` | [51.78](data/alkene-theta/010.vibspectrum) | 186.8 |
| 011 | [SDF](data/alkene-theta/011.sdf) | [XYZ](data/alkene-theta/011.xyz) | `HRBADUQETDAUNC-RYFFNZHPSA-N` | [57.05](data/alkene-theta/011.vibspectrum) | 252.4 |

The mixed arrangements required strained starting geometries. We generated trial structures with prescribed arm directions, used temporary local restraints during MMFF94 preparation of the mixed cases, released them and optimized. From the deposited SDFs we optimized neutral singlets in the gas phase with GFN2-xTB 6.7.1, tight convergence and no restraints, then evaluated the Hessian at each geometry. All 360 internal vibrational modes of each 122-atom model are positive. All four optimized XYZ files reproduce the full input adjacency by distance perception. The three C=C bonds in each structure have Wiberg indices between 1.76 and 1.83. The selected mixed conformers lie **179–252 kcal/mol** above the selected 000 conformer on this surface. That large separation limits the physical claim to local minima. Lower conformers, interconversion barriers and experimental isolation remain open. [GFN2-xTB method](https://doi.org/10.1021/acs.jctc.8b01176) · [Coordinates, spectra and bond orders](data/alkene-theta/)

The [xTB output excerpts](data/alkene-theta/xtb-run-excerpts.txt) record convergence, electronic energies and imaginary-mode counts for each calculation. The [file checksums](data/alkene-theta/SHA256SUMS) cover the deposited data.

To repeat the quantum calculation, retain all explicit hydrogens when exporting an SDF to XYZ. Run `xtb start.xyz --gfn 2 --opt tight --parallel 1`, followed by `xtb xtbopt.xyz --gfn 2 --hess --parallel 1`. The following commands replay the stereochemical tests with RDKit 2025.09.6.

```sh
python tools/theta_alkene_stereo.py docs/papers/data/alkene-theta/*.sdf
tracer=$(python tools/theta_alkene_stereo.py --write-tracer docs/papers/data/alkene-theta/001.sdf)
python tools/theta_alkene_stereo.py --tracer-smiles "$tracer"
python validation/ring-chronology/check_alkene_network_switching.py
```
