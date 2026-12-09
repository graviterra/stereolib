# Exchanging the ends of a saturated three-ring diether

The [48 relaxed models](data/diether-hydrogenation/mmff-stereo-orbits.sdf.gz) on one isotope-free C₇₀H₁₃₆O₂ constitution occupy **exactly 36 classes of embedded heavy graphs marked with their four local R/S assignments**. Including the mirror of every model gives **exactly 46 classes**. These are finite counts for this packet under proper ambient equivalence. Both totals also hold when every bond must stay straight and the four ligand tetrahedra must remain nondegenerate throughout. Thirty explicit paths provide the required equivalences under this stronger rule.

| Family | Proper end exchange | Possible action of a reflection symmetry on the heavy graph | Classes in 48 | Classes including mirrors |
|---|---|---|---:|---:|
| Unlink | Yes | A reflection can fix every atom | 10 | 10 |
| Negative triple sign | Yes | None | 10 | 20 |
| Positive triple sign | No | A reflection can exchange the ends | 16 | 16 |
| **Total** | | | **36** | **46** |

Here an entry about a reflection means equivalence to a mirror image, possibly after deforming the graph. The model allows bonds to bend during isotopy and carries the four local assignments as marks on their atoms. Adding explicitly labelled terminal hydrogen bonds does not change this marked count, by the [extension of a prescribed isomorphism over pendant edges](registration-and-ring-names.md). It does not impose an energy bound.

## What an end exchange identifies

In the deposited atom order, the four letters give the ordinary R/S descriptors at atoms 19, 33, 43 and 57. The two identical terminal rings can exchange, reversing this order. The [graph and CIP replay](../../validation/ring-chronology/check_diether_stereo_orbits.py) establishes that identity and reversal exhaust the possible actions of the heavy-atom graph on the four centres. Four strings are palindromes. The twelve other strings form these six pairs.

| Source | End-exchanged target | Certified time intervals summed over the 3,003 bond pairs and four centres |
|---|---|---:|
| RRRS | SRRR | 3,007 |
| RRSR | RSRR | 3,039 |
| RRSS | SSRR | 3,023 |
| RSRS | SRSR | 3,056 |
| RSSS | SSSR | 3,053 |
| SRSS | SSRS | 3,032 |

## Why the paths prove equivalence

The [end-exchange replay](../../validation/ring-chronology/check_diether_end_exchange.py) maps each target back to the source atom order using the unique end-exchanging graph isomorphism. An integer quaternion supplies a rigid proper rotation of that target. Linear interpolation of corresponding coordinates then gives an explicit path between the models. The endpoint coordinates are the deposited six-decimal values, and all certificate arithmetic uses integers after clearing denominators.

The replay includes all 72 heavy atoms and the hydrogen at each of the four stereocentres. For each pair of its 78 bonds it proves separation throughout the closed time interval. Incident bonds meet only at their common vertex. When one separating plane is insufficient for the entire interval, the replay bisects time and certifies the two halves. At each stereocentre it additionally checks signed volumes of the four ligands and of each tetrahedron formed by replacing one ligand with the central atom. Their cubic Bernstein coefficients certify their strict signs, so the centre stays inside a nondegenerate ligand tetrahedron throughout. This gives an isotopy of a finite piecewise-linear spatial graph, which extends to an ambient isotopy.

The 132 remaining hydrogens occur in pairs on CH₂ sites. They can also be carried along. First shrink their bonds along their initial segments into disjoint small balls around their own carbons. Over a compact path of embedded graphs the balls may be chosen to avoid all nonincident bonds, vertices and one another. The two heavy-bond directions at each such carbon are distinct moving points on its small sphere. Transport the two hydrogen directions avoiding those points and each other. This is possible with prescribed endpoints because the two punctures can be transported continuously over an interval and the configuration space of two distinct ordered points on a twice-punctured sphere is path connected. Finally extend the pendant bonds along their destination segments. This is an existence argument for the CH₂ hydrogens. Only the four stereochemically decisive hydrogen paths were certified numerically with exact arithmetic.

## A symmetry drawing for both linked graphs

The [diamond replay](../../validation/ring-chronology/check_diether_diamond_symmetries.py) interpolates each linked all-R heavy graph to the same drawing of three diamonds. The 24 atoms of each ring subdivide the sides of one diamond. The three planes are xy, yz and zx. Each ring has semiaxes 7 and 3, with the long axis respectively x, y and z. Along each signed coordinate axis the rings in the two incident planes meet that ray at radii 3 and 7. The two bonds joining rings are the radial segments between these radii on the negative y and negative z axes. The exact straight interpolations from the two archived all-R records certify all 2,701 pairs of heavy bonds, using 2,722 terminal time intervals in the negative family and 2,738 in the positive family. The [existing isotopies to the parent](../../validation/ring-chronology/check_diether_stereo_orbits.py) carry this result to the other 15 heavy graphs in each family, preserving atom correspondence.

Here is an explicit end exchange in the compactified space. Write a nonzero point as a radius r times a unit vector u. For the negative family let Q exchange y and z. For the positive family let Q also negate x. Both orthogonal maps exchange the terminal ring planes and preserve the middle plane. On a great circle in ring plane j, let Rⱼ(u) be the radial distance to its diamond. Set

\[
c(u)=R_j(u)R_{Qj}(Qu).
\]

At each signed axis the two incident definitions both give 21, so this is one positive continuous function on the three great circles. Extend it positively over the eight intervening spherical triangles, for example by interpolating to 21 at their centres. The map

\[
(r,u)\longmapsto \bigl(c(u)/r,Qu\bigr)
\]

exchanges zero with infinity and is a homeomorphism of the three-sphere. Its definition sends every whole diamond to the required diamond and exchanges the two radial bonds. Plain spherical inversion alone generally bends a straight diamond side. The directional factor supplies the necessary radial adjustment. Its positive magnitude can be continuously deformed to a constant, so the orientation of the homeomorphism is the product of the sign of Q with the minus sign of radial inversion. Ordinary inversion composed with an orthogonal map of determinant −1 becomes a proper rotation on the stereographic three-sphere after rescaling. Consequently the negative exchange preserves ambient orientation and the positive exchange reverses it.

It remains to match the chemical vertices. The four hubs map to their required partners exactly. Along each of the other four topological edges, the replay compares the angular direction leaving the mapped hub with the direction required by the unique element-preserving end exchange. The signs agree. The intermediate degree-two atoms can therefore slide in order along each arc to their designated positions, including both oxygens. Such an increasing reparametrization of an interval extends across its tubular neighbourhood and can fix its endpoints. A direct piecewise-linear version uses the eight compactified coordinate octants. Each quadrant of a coordinate plane is a disk bounded by two rays connecting zero to infinity. Each ray has the two marked radii and each quadrant contains one straight diamond side joining the appropriate marks. On each ray take a piecewise-linear map that reverses radial order and exchanges 3 with 7. Map each side to its target side, in the required direction. Within a quadrant the side divides the disk into two disks. Triangulating and coning extends their boundary maps over both disks. These maps agree on shared rays. The compactified octants are three-balls, so coning their boundary maps completes a piecewise-linear homeomorphism of the three-sphere. The same sign calculation applies. For compact graphs the equivalences in the three-sphere hold in ordinary three-space. The point at infinity can be returned along a path in the connected complement by an ambient isotopy fixing the graph.

In the unlink control, projection along (−1,−1,1) has no crossings anywhere in the heavy graph. Flattening along that direction deforms the graph to a planar drawing fixed pointwise by reflection. A proper end exchange was established independently by the six paths above.

## Why the count is exact

A spatial symmetry must carry every oriented edge meridian to the meridian of the image edge, with inversion for a negative edge direction or a negative ambient orientation. [An exact enumeration into the 20-element affine group over the field of five elements](diether-affine-meridians.md) proves that the positive graph cannot exchange ends under a proper motion. The same test excludes both possible orientation-reversing symmetries of the negative graph. It returns the same results on all 32 linked records. A second [free-group replay](../../validation/ring-chronology/check_diether_peripheral_group.py) computes the entire automorphism orbit of the six meridian conjugacy classes at minimum total word length. It uses the [Wirtinger presentation for spatial graphs](https://doi.org/10.1007/s11005-025-02004-0) and [Whitehead peak reduction for tuples of conjugacy classes](https://msp.org/gt/2009/13-2/gt-v13-n2-p07-p.pdf). Both methods share the exact crossing and vertex extractor. The diamond symmetries prove the positive statements for which a group test alone would be insufficient.

All 16 four-letter strings occur on each bare embedded graph with verified atom correspondence. In the [marked-graph classification](registration-and-ring-names.md), a family with a proper end exchange identifies reversal pairs and has ten classes. A family without one has all sixteen. The three mirror-even triple readings separate the initial families. Only the negative family contributes a new heavy-graph hand on reflection, adding ten classes. For each of the other families all possible assignments on the mirrored heavy graph can already be matched among the original sixteen. This proves both totals in the table.

The 46 configurations include **six achiral classes and twenty enantiomer pairs**. In the positive family a mirror acts on an ordered four-letter string by reversal and complementation. Exactly four strings are fixed, leaving six mirrored pairs. In the unlink the four fixed strings reduce to two reversal classes, leaving four mirrored pairs. The ten original negative configurations each pair with a new mirror configuration. This classification uses the spatial symmetries proved above, including the oxygen labels.

## Keeping the bonds straight throughout

The constructive diamond symmetries permit curved intermediate bonds. A separate set of **thirty explicit straight-bond paths** now attains the same counts. In each path the 72 heavy atoms and the four hydrogens at the stereocentres have specified trajectories, and the remaining 132 hydrogens can be carried by the pendant-bond construction above.

* The [six unlinked end exchanges](../../validation/ring-chronology/check_diether_end_exchange.py) realize every distinct reversal pair.
* The [eight unlinked mirror paths](../../validation/ring-chronology/check_diether_unlink_mirrors.py) connect one record to the reflected coordinates of its four-letter complement using the same atom ordering. Reflecting each path and reversing time covers the opposite comparison. This covers all sixteen records.
* The [sixteen linked paths](data/diether-straight-paths/README.md) realize six required end exchanges in the negative family and ten mirror matches in the positive family. Their [verifier](../../validation/ring-chronology/check_diether_straight_paths.py) checks 622 successive linear interpolations with 1,872,190 terminal interval certificates for bond-pair separation and centre configuration.

All thirty paths keep every stereocentre strictly inside its ligand tetrahedron. The spatial group obstructions continue to apply when motions are restricted to straight bonds. Consequently the 36 classes in the archived packet, the 46 in its mirror completion and the six achiral members of that completion also hold for this stronger mathematical motion model. These paths may stretch and compress bonds considerably. They establish neither low-energy interconversion nor a chemical mechanism or laboratory lifetime.

The [all-atom replay and core reduction](straight-bond-ring-configurations.md) now supply explicit trajectories for every hydrogen in all 30 comparisons and check all 210 bonds.
