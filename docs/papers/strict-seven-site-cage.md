# A seven-carbon cage in which every strictly tetrahedral drawing has a distinct mirror

Take four labelled sites U₀,…,U₃, each bonded to all three labelled sites A₀,A₁,A₂. Attach one hydrogen to each Uᵢ. This is the formal C₇H₄ skeleton K₄,₃ with four pendant hydrogens. Require every carbon to stay strictly inside the tetrahedron of its four ligands, every bond to remain one straight segment, and different bonds to meet only at a shared endpoint. Lengths and angles may vary.

Exactly **1,248 labelled components** occur. When all exchanges of constitutionally equivalent sites are allowed, they reduce to **twelve classes in six mirror pairs**. No class can move to its mirror. In particular, this graph does not require isotope labels to exhibit handedness under those geometric constraints. The classification makes no prediction of synthetic accessibility, bond lengths, activation barriers, or CIP descriptors. It allows nuclear positions far outside ordinary molecular geometry.

| Persistent local conditions on this skeleton | Fixed labels | After all allowed exchanges | Self-mirror | Mirror pairs |
|---|---:|---:|---:|---:|
| Only the four U carbons strict | 984 | 13 | 3 | 5 |
| Only the three A carbons strict | 276 | 5 | 1 | 2 |
| Every carbon strict | 1,248 | 12 | 0 | 6 |

The first two rows come from [three-base majority orders](three-pole-majority-theory.md) and [four shared ligands](common-tetrahedron-ring-motion.md). Adding a constraint can exclude whole families of inputs as well as separate classes within the surviving family.

## Normalizing the plane of the three interior sites

Choose the ordered tetrahedron U as a barycentric frame. Its orientation contributes a binary sign. The three A sites have strictly positive coordinate rows summing to one. They are noncollinear, and their plane Π must contain none of the four Uᵢ. The latter condition is precisely the strict three-ray requirement at each U after its H is removed. Conversely the hydrogens can always be restored: take Hᵢ=4Uᵢ−ΣⱼAⱼ, making Uᵢ the centroid of its four ligands. This does not create intersections. The open Uᵢ–Hᵢ spoke lies outside the tetrahedron with barycentric coordinate i greater than one and all others negative. Any strict choice of that hydrogen lies in the same exterior cone, being Uᵢ minus a strictly positive linear combination of the three vectors from Uᵢ to the A sites. The cone is convex, so these hydrogens carry no further obstruction and can follow any core motion.

In homogeneous barycentric coordinates write the equation of Π as Σ hᵢwᵢ=0. Compute h as the nonzero vector of alternating three-by-three minors of the three A rows. Strictness gives hᵢ≠0 for every i. There must be signs of both kinds because each row of A is positive. Fix the overall sign by h₀>0. The positive corners and negative corners partition U into two nonempty parts. There are four possible singleton–triple partitions and three possible pair–pair partitions.

Multiply each barycentric coordinate by |hᵢ| and divide the new row by its sum. This positive diagonal projective map fixes the four corners and sends the plane to the canonical section
\[
\sum_{i\in P}w_i=\sum_{i\notin P}w_i=\tfrac12 .
\]
It maps straight segments in the tetrahedron to straight segments, since homogeneous linear interpolation becomes a reparametrized convex combination after the positive normalization. Invertibility preserves intersection and strict containment. There is a continuous motion to this section using the diagonal entries |hᵢ|ᵗ, 0≤t≤1. The overall scaling of h cancels in every normalization. Thus a normalized endpoint criterion is necessary and sufficient for the original drawings.

## Turning spoke contacts into forbidden directions

Work in the affine hyperplane Σwᵢ=1. For two corners Uᵢ,Uⱼ on the same side of the canonical section, their signed heights above Π are equal. Their difference eᵢ−eⱼ therefore lies parallel to Π. For each such pair its direction is forbidden for every edge of the triangle A₀A₁A₂. To prove this, consider the three spokes from Uᵢ to A and the three from Uⱼ to A. At a fractional height t above the A plane, the points on these spokes read t Uᵢ+(1−t)Aₖ and t Uⱼ+(1−t)Aₗ. For 0<t<1, equality is possible only if the difference Aₖ−Aₗ is parallel to Uᵢ−Uⱼ. Conversely, for parallel nonzero differences, interchange k,l if necessary, and the ratio t/(1−t) ranges over every positive value. A contact must occur. Opposite-side corners cannot meet off the section. Within the six spokes at the same side pair, spokes sharing a corner or an A site do not overlap because the A sites are distinct in the common plane and the corners are distinct at equal height. Noncollinearity of the A triangle must be imposed in addition to these contact tests.

There are d=3 distinct forbidden directions for a singleton–triple partition (the edges of the triple's face) and d=2 for a pair–pair partition (the two disjoint tetrahedral edges). Choose the first direction as a horizontal axis in Π and any second direction for a vertical basis vector. All three sites have distinct y coordinates. Record their increasing order $a,b,c$. For each of their three displacements in the order ab, ac, bc, define the slope $s=\Delta x/\Delta y$. The d−1 other forbidden directions give distinct finite slopes and cut the real line into d open intervals. The direct slope $s_{ac}$ is a strictly weighted average of $s_{ab}$ and $s_{bc}$. These outer slopes cannot agree because the three A sites are noncollinear. Consequently we have either
\[
 s_{ab}<s_{ac}<s_{bc}\quad\text{or}\quad s_{ab}>s_{ac}>s_{bc}.
\]
The direction of this ordering, and the interval containing each of the three slopes, are invariant along every motion.

These discrete readings suffice. Choose any strictly ordered three slopes in their prescribed open intervals. With yₐ=0 and y꜀=1, the required height of the middle point is $t=(s_{bc}-s_{ac})/(s_{bc}-s_{ab})$, strictly between zero and one. Set the planar points to $(0,0),(ts_{ab},t),(s_{ac},1)$. They have precisely the prescribed slopes. Translate and scale the triangle by any positive amount small enough to fit strictly inside the canonical section polygon. For each shape the allowed joint translations and positive scales are given by strict linear inequalities and form a nonempty convex fibre. A continuous reference choice is obtained by sending its first vertex to the polygon barycentre and scaling by a small constant divided by one plus the largest absolute displacement of a vertex. The possible ordered slopes form a convex open domain. Move each endpoint within its fibre to the reference placement, interpolate the slopes using the section just described, and restore the final translation and scale. This supplies a path of embeddings. Thus the chart has no hidden disconnected realization spaces.

## Exact counts and controls

For each partition and tetrahedron orientation there are six choices of y ordering, two choices of slope ordering, and $\binom{d+2}{3}$ ways to choose a weakly increasing list of three interval indices (read in increasing slope order). Every such list allows three strictly increasing slopes. The count is therefore
\[
 2\bigl(4\cdot 12\tbinom{5}{3}+3\cdot 12\tbinom{4}{3}\bigr)=1,248.
\]
Permutations in S₄ on the four U sites and S₃ on the three A sites are allowed when labels are removed. The [replay](../../validation/ring-chronology/check_strict_seven_site_cage.py) constructs every slope chamber from rational coordinates. It checks every full eleven-atom realization including its restored hydrogen bonds, and applies adjacent transpositions generating both permutation groups to those actual coordinates in barycentric form. Reflection reverses the ordered tetrahedron orientation while preserving its internal barycentric data. The resulting twelve orbits have no self-mirror orbit. The [endpoint reader](../../tools/strict_seven_site_cage.py) additionally agrees with direct Cartesian segment, interior and coplanarity tests on 600 alternative positive rational row triples including degeneracies.

The symmetric-looking connectivity alone would not give this conclusion. The three interior carbons must form a proper triangle, and that triangle cannot rotate freely in its section. Directions determined by same-side corner pairs are exactly where bonds would pass through one another.
