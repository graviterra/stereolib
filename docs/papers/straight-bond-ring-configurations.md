# Which parts of a molecule can obstruct a straight-bond ring motion?

The 48 deposited structures of the saturated three-ring diether C₇₀H₁₃₆O₂ give **exactly 36 configurations even when all 210 bonds must stay straight and all four stereocentres must preserve their hands throughout the motion**. Including the 48 reflected structures gives exactly 46 configurations, comprising six achiral forms and twenty enantiomer pairs. The earlier range of 36 to 42 left open whether a topologically permitted end exchange could actually be made with the available atoms as bond endpoints. The paths below settle that question for these structures. The pendant-atom argument also gives a criterion for other molecular graphs.

[Download the full reproduction package](data/reproduction/straight-bond-ring-configurations.zip) and extract it before running the molecular checks. [Viewer instructions and related studies](ring-motion-replays.md).

[Watch the end exchange and a self-mirror configuration](data/diether-straight-paths/motion.html) · [Look up all 46 configurations](data/diether-complete-names/atlas.html)

## Where the six disputed identifications went

Read the four stereocentres from one end of the negative triple-sign form. RRRS and SRRR agree if the molecule can exchange its ends. The same question arises for five other reversal pairs. An ordinary end permutation establishes their chemical correspondence but gives no motion. In each of the six cases we now have a path between the actual MMFF94 coordinates. The positive triple-sign form admits no such proper exchange. Its sixteen original assignments remain distinct by the separate [finite-group obstruction](diether-affine-meridians.md).

| Required comparison | Paths | Continuous intervals in the all-atom witnesses |
|---|---:|---:|
| Negative form, exchange the ends | 6 | 276 |
| Positive form, compare to the mirror after exchanging ends | 10 | 410 |
| Unlinked form, exchange the ends | 6 | 30 |
| Unlinked form, compare to the mirror with the ends fixed | 8 | 40 |
| **Total** | **30** | **756** |

The ten positive mirror comparisons include four self-mirror words and six pairs. The eight unlinked mirror comparisons suffice for all sixteen words since reflection is an involution. Reflection also transports a path between two original structures to a path between their mirrors. Together with the lower bounds, these identifications give the stated counts. They classify this packet and its reflected coordinates only.

## What the coordinates prove

A motion through the three-sphere suggested how to exchange the terminal loops in the linked forms. We used samples from that construction to design waypoints, joined the atoms at each waypoint by ordinary straight bonds, adjusted one neighbour of each stereocentre to preserve its hand, and checked the resulting paths. A conformal map of all space would generally bend a bond. On three of the actual inputs a [four-atom determinant calculation](conformal-straight-bond-motion.md) explains why the unadjusted inversion at the chosen pole had to fail. The actual witnesses interpolate atom coordinates linearly between consecutive waypoints. [Construction and linked waypoints](data/diether-straight-paths/README.md)

All 208 atoms are present in the final replay. Starting from the four stereogenic C–H bonds and the heavy graph, the reader restores the other 132 hydrogen atoms at their original coordinates, shortens their bonds at fixed heavy geometry and turns each pair towards opposite short directions. It carries them along the verified path and restores the destination geometry. The rational proper rotations at some destinations merely align two coordinate systems. Each can be undone by a rigid rotation. Hydrogen correspondences at each CH₂ group are explicit.

The [all-atom verifier](../../validation/ring-chronology/check_diether_all_atom_paths.py) checks **21,945 unordered pairs of bonds per interval**, including incident bonds. For each stereocentre it bounds the signed volume of the four ligands and the four volumes obtained by substituting the central carbon. Strict signs prevent inversion or a degenerate tetrahedron, and keep the centre in its interior. Separation along one coordinate at both ends of an interval proves separation in that coordinate throughout. The remaining pairs use exact integer separating-plane tests and, when needed, subdivision in time. Across the 30 paths this gives **16,590,420 bond-pair interval checks and 3,024 stereocentre interval checks**. The endpoint comparisons, atom maps and motion are all replayable.

The allowed motions impose no minimum bond length, fixed bond angle, excluded volume for atoms or energy threshold. For example, the transported CH₂ hydrogens in the witness are only about 0.00362 Å from their carbon. These are proofs of geometric equivalence. They cannot predict reaction barriers or laboratory interconversion.

A stronger [tetrahedral 2-core theorem](tetrahedral-ring-core.md) identifies exactly which of those continuous geometric constraints must remain when the side chains are removed.

## The general result for free terminal atoms

Fix the atom correspondence in advance. Suppose a molecular graph is realized by distinct points and nonzero straight segments in three dimensions, with bonds meeting only at their common vertices. A **free terminal atom** has one incident bond. Its position enters no additional condition on the motion, and its bond may change both length and direction. Keep the atom's chemical identity and its specified correspondence. Delete only its coordinates and bond for the motion test.

**Theorem.** Two embeddings with given endpoint coordinates are connected by an allowed motion with that correspondence if and only if the two embeddings obtained by deleting the free terminal atom are connected with the restricted correspondence. The retained atoms may obey further conditions, including fixed distances, provided these depend only on the retained coordinates and allow pauses along a path.

Restriction proves necessity. For sufficiency, let the retained atoms follow a continuous path over a closed time interval, and let the deleted atom have parent A. The distances from A to every nonincident retained segment and every other retained vertex are positive throughout. Compactness and finiteness give one positive lower bound whenever such distances occur. Choose a small radius below this bound and below the terminal bond lengths at the two endpoints. The ball of that radius about A can meet only incident segments. They occupy finitely many outward directions.

At any one time choose a unit vector different from every occupied direction. Continuity keeps it free on a neighbourhood of that time. A finite partition of the path can be chosen so that on each closed subinterval one such direction remains available. Carry the terminal atom at the chosen radius in that direction, moving with A. At a change of direction pause the retained motion. The sphere about A minus finitely many occupied directions is path connected, so the terminal atom can turn from the old to the new direction without touching another bond. At the initial and final geometries, shorten or lengthen along the actual terminal bond and use the same spherical argument to match its prescribed direction. All segments remain straight and nonzero throughout. This restores both prescribed endpoints.

For a finite piecewise-affine retained path there is a useful shortcut. On one interval an incident bond vector lies in the span of its two endpoint vectors. A single rational direction outside the finitely many such proper subspaces avoids all incident directions for the whole path. Several terminal bonds at the same atom can be attached in distinct directions. The numerical certificate above verifies its chosen directions directly.

**Consequence for rings.** Repeatedly strip free leaves, stopping at every coordinate used in a geometric stereo or other motion constraint. Any motion of the remaining graph extends in reverse deletion order with the prescribed atom correspondence. Thus a whole freely jointed side chain, however it initially winds around a ring, cannot by itself separate two straight-bond configurations when its bond lengths may vary freely. For a connected graph with one cycle and only endpoint markings, the motion question reduces exactly to the connected component of its polygon with its original number of edges. The constitution and all endpoint markings still determine which polygon correspondences are allowed. For a stereocentre required to preserve a signed tetrahedron during the motion, retain all coordinates defining that tetrahedron.

This statement is about path components. It does not say a terminal atom has no effect on other topological properties of configuration space, or that a chemical side chain with fixed bond lengths can always be pulled free. Nor may one suppress an atom of degree two along a ring. [Calvo's polygon-space theorem](https://arxiv.org/abs/math/9904037) gives six-edge trefoils of the same handedness that cannot reach each other with the prescribed vertex correspondence. Allowing additional bends in their ring bonds would lose that distinction.
