# An executable configuration name for rings with three to seven straight bonds

For a connected graph with exactly one cycle of three to seven bonds, the [short-ring reader](../../tools/short_ring_motion_name.py) returns the same name for two inputs exactly when their specified atoms and bonds can be matched through a motion with straight, nonintersecting bonds. Bond lengths and angles may change. Trees of arbitrary finite size can hang from the ring. The JSON input can additionally require any set of explicit four-ligand centres to retain their hands, with the central atom strictly inside its ligand tetrahedron throughout.

[Download the full reproduction package](data/reproduction/straight-bond-ring-configurations.zip) and extract it before running the molecular checks. [Viewer instructions and related studies](ring-motion-replays.md).

This is a research identifier for the stated motion model. The geometry examples are mathematical polygons. Their coordinates do not establish a realizable knotted cyclohexane or cycloheptane, an energetically accessible path or a preferred IUPAC name.

## One labelled bond changes the answer

The two integer-coordinate examples [A](data/short-ring-motion/edge-marked-hexagon-a.json) and [B](data/short-ring-motion/edge-marked-hexagon-b.json) have six ring atoms, the same distinguished undirected bond and the same left-handed trefoil. Their ordinary ambient knot names agree. The straight-bond reader assigns component **+1** to A and **−1** to B. Thus they cannot interconvert while six straight segments and the bond identity are maintained. A single distinguished *atom* allows the two components to merge.

| Distinguishing feature on the six-cycle | Straight-bond classes, including unknot and both trefoil hands |
|---|---:|
| No feature, one labelled atom, or a tree attached at one atom | 3 |
| Two identical isotope labels separated by one atom | 3 |
| Two adjacent identical isotope labels | 5 |
| Two identical trees attached at adjacent atoms | 5 |
| One distinguished undirected bond | 5 |

[Jorge Alberto Calvo, *Geometric knot spaces and polygonal isotopy*, Theorems 1 and 2](https://arxiv.org/pdf/math/9904037#page=11), classifies ordered six-stick polygons by trefoil handedness and geometric curl. Moving the chosen first vertex forward one step changes the sign of curl. Reversing traversal while fixing that vertex also changes its sign. A reflection symmetry of a cycle that fixes a distinguished vertex thus exchanges the two curls. The symmetry fixing a distinguished edge exchanges its two vertices as it reverses traversal. The two sign changes cancel. Here a bond label is part of the constitution. The calculation imposes no alkene planarity.

## A geometric mirror pair without an assigned CIP centre

Attach F and Cl to the same ring carbon and require that carbon to stay strictly inside its four-ligand tetrahedron. The other two ligands are the two constitutionally equivalent paths around the ring. Compare two structures in which **every ring vertex stays at the same coordinates** and only the locations of F and Cl are exchanged. This is one fixed constitution, with a single chosen four-ligand frame.

| Ring polygon | Ordinary identifiers for the coordinate pair | What the straight-bond name finds |
|---|---|---|
| Six-stick left trefoil, C₆H₁₀ClF | Same full Standard InChI, key `WXZPTPUIYMOMRA-UHFFFAOYSA-N`. No assigned atom CIP descriptors | [A](data/short-ring-motion/geminal-F-Cl-hexagon-a.json) and [B](data/short-ring-motion/geminal-F-Cl-hexagon-b.json) differ. Both still have the same trefoil hand. |
| Seven-stick figure-eight, C₇H₁₂ClF | Same full Standard InChI, key `PVGJRLHZTYLGGO-UHFFFAOYSA-N`. No assigned atom CIP descriptors | [A](data/short-ring-motion/geminal-F-Cl-heptagon-a.json) and [B](data/short-ring-motion/geminal-F-Cl-heptagon-b.json) differ, and **B equals the mirror of A** in this motion model. |

To see where the distinction comes from, start at the substituted carbon. Pick a ring direction and order its four neighbours as predecessor, successor, F, Cl. Call the sign of this frame p. Reversing traversal swaps the first two neighbours and negates p. The curl of a six-stick trefoil changes sign under that same reversal, as does Ξ of a seven-stick figure-eight. Their product with p is therefore independent of the arbitrary choice of ring direction. Swapping the F and Cl coordinates with the ring fixed changes only p and reverses the product.

A spatial mirror also negates p. For the six-stick trefoil it reverses ambient trefoil handedness, so the two deposited left trefoils are distinct without being a mirror pair. For the seven-stick figure-eight, reflection preserves Ξ and ambient knot type. The product changes sign exactly as it did for the F/Cl exchange. Completeness of the component name establishes the mirror match. In both examples the [ordinary ambient-graph reader](../../tools/single_ring_name.py) matches the pair even with the frame recorded, and the straight-bond reader also matches them if the strict frame is omitted. Replacing Cl with a second F erases the distinction. Thus neither the four local ligands nor the undecorated ring alone detects the result.

RDKit assigned no atom CIP descriptors to either member of either pair. The ring models contain very short and long segments and impose an explicit non-inversion condition on that one carbon. This calculation gives no experimental claim about ordinary 1-chloro-1-fluorocyclohexane or 1-chloro-1-fluorocycloheptane.

## Calculation and completeness

First validate the embedding of every input atom and bond. Extract the unique cycle and try its possible first vertices and traversal directions. For each based, directed cycle compute a canonical encoding of the **whole** coloured graph and its local relations. Pair that encoding with the geometric component of the cycle **in the same order**. The least such pair forms the name together with the ambient knot type. Equal names therefore exhibit an atom correspondence that preserves both the markings and the ring component.

* Three to five vertices have a single geometric component.
* At six vertices, three signed segment–triangle intersection numbers recover the unknot or the trefoil hand. The sign of a scalar triple product supplies curl on trefoils. An exact infinitesimal perturbation resolves ties in the triangle calculation. Perturb vertex i by t times (i, i², i³). Each four-point volume is a cubic whose leading coefficient is a nonzero Vandermonde determinant. Its lowest nonzero coefficient gives its sign for positive sufficiently small t. Embeddedness is open, so this computation leaves the component unchanged.
* At seven vertices only the unknot, the two trefoil hands and the figure-eight occur. Their four Jones polynomials are distinct, so the polynomial identifies the ambient type in this finite catalogue. For a figure-eight the [exact reader for Calvo's invariant Ξ](../../tools/heptagon_motion_class.py) supplies the remaining sign. Cyclic shifts and spatial reflection preserve Ξ. Reversing traversal changes it. Three identical labels at positions 0, 1 and 3 can therefore separate two seven-stick figure-eights that each match their own mirror. See [Calvo, Theorem 3](https://arxiv.org/pdf/math/9904037#page=15).

The [straight-bond extension result for pendant trees and explicit tetrahedra](tetrahedral-ring-core.md) supplies the passage from the cycle to the full molecular graph. A free terminal branch can be shortened near its parent. Where a strict tetrahedron is requested, its orientation is retained as part of the local data. With two ring neighbours at such a centre, a core path can avoid collinear incident rays. The allowable direction for a third ligand lies in a specified open hemisphere, and the fourth can be chosen inside the opposite positive cone. These choices allow the prescribed hand to be transported as pendant branches are restored.

## Input and replay

JSON fields `vertex`, `bonds` and `xyz` give atom colours, coloured edges and exact coordinates. Coordinates may be integers or rational strings. Optional `relations` give named static relations on ordered atom tuples. Optional `tetrahedral_centers` is a list of zero-based atom indices. Each selected atom must have four explicit neighbours. The reader checks strict containment and encodes its hand by all twelve positively oriented ligand orders. It assigns no CIP priorities. If two ligands are chemically exchangeable, a valid atom correspondence can still identify apparent inversions. Omitting the list imposes no continuous tetrahedral constraint. The SDF adapter rounds input coordinates to millionths of an ångström and treats its stereo labels as static attributes.

Run the following with RDKit, Regina and pynauty available.

```sh
python3 tools/short_ring_motion_name.py docs/papers/data/short-ring-motion/edge-marked-hexagon-a.json
python3 validation/ring-chronology/check_short_ring_motion_name.py
```

The [replay](../../validation/ring-chronology/check_short_ring_motion_name.py) verifies the graph and isotope controls above, relabels atoms, compares to the ambient ring namer, and tests adjacent tetrahedra on a ring and in a branch. Independent Jones calculations agree with the signed intersection calculation on all 4,870 embedded hexagons in a seeded sample of 5,000 integer-coordinate rings. The general completeness claim follows from the component classification and extension argument. The sample checks their implementation.
