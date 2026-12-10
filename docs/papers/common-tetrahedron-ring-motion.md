# Motion of any number of bridgeheads inside one ligand tetrahedron

On the seven-site graph K₄,₃, require the three four-coordinate sites to lie strictly inside the tetrahedron of their four shared neighbours. There are **276 straight-bond motion components** with all sites numbered. Permitting all exchanges within each of the two parts gives **five classes, one self-mirror and two mirror pairs**. These are counts for specified geometric constraints. No local hand at a three-coordinate site is prescribed. The result concerns an abstract skeleton with positive, variable bond lengths and unrestricted angles; it neither assigns CIP priorities nor asserts that all classes are physically accessible.

## Complete criterion for K₄,ₙ

Let U₁,…,U₄ be the labelled corners, and let each labelled apex A be joined to all four corners. Take n ≥ 1 and assume every apex stays strictly inside the common, nondegenerate tetrahedron. The graph has no other bonds. Optional edges of the base tetrahedron itself can also be included: each open spoke is in the tetrahedron interior, and base edges only meet their incident spokes at a corner. Throughout a motion the orientation of the tetrahedron is fixed.

Write the positive barycentric coordinates of apex A as aᵢ, with sum one. For another apex B write its coordinates as bᵢ. Order the four ratios bᵢ/aᵢ. There is an embedded drawing exactly when the second and third ratios differ for every pair of apices. Write L(A,B) for the two corner indices below this gap. The tetrahedron orientation and the indexed sets L(A,B) **completely determine the component**, for any number of apices. The [coordinate reader](../../tools/four_pole_ring_motion.py) uses rational arithmetic and reads one set for each pair in input order.

To see what the gap means, a point shared by spokes A–Uᵢ and B–Uⱼ must have barycentric positions sA+(1−s)Uᵢ and tB+(1−t)Uⱼ, with 0<s,t≤1. For different corners i,j this gives equal ratios rₖ=rₗ=s/t=r at the other two corners, together with rᵢ≥r≥rⱼ. Conversely these comparisons produce the contact: put t=1/[1+aⱼ(r−rⱼ)] and s=rt. Their values are in (0,1], as follows from Σaᵢrᵢ=1, and the remaining coordinates agree. An overlap at the *same* corner requires equality of three ratios, so it too is excluded. Spokes at a single strict apex only meet there, and there are no additional three-body contacts to check. This two-apex calculation was established in the [two-bridgehead analysis](two-pole-ring-motion.md).

The extension to arbitrary n depends on one change of coordinates. Write aᵢ=exp(xₐᵢ)/Σⱼexp(xₐⱼ). The additions of a common constant to any one row are immaterial. Prescribing all sets L requires exactly the strict linear inequalities

\[
x_{Bi}-x_{Ai}<x_{Bj}-x_{Aj}\qquad(i\in L(A,B),\ j\notin L(A,B)).
\]

Fixing one entry in each row to zero gives an open convex polyhedral cone whenever the comparisons are consistent (all of Euclidean space when there are no inequalities). Thus a profile is feasible precisely when this simultaneous system has a solution. For nonempty inequalities homogeneity allows a common rescaling to impose a margin of at least one, an ordinary linear-feasibility problem with integer coefficients. A rational solution may be scaled to integer entries. Using powers of 2 in place of exponentials then produces rational barycentric coordinates with exactly the chosen comparisons. Orientation contributes an independent binary choice.

For two realizations with equal signs and profile, bring their ordered corner tetrahedra into coincidence by a proper affine change of coordinates, which is connected to the identity. Linearly interpolate the logarithmic coordinates. Every required strict inequality persists for the whole motion. Equivalently the positive barycentric rows along this path are componentwise weighted geometric means of the endpoint rows, followed by renormalization at each apex. Necessity of the criterion follows from the gap, since the two low sites can change only through a middle tie. The origin in the logarithmic chart need not belong to a nonempty strict cone. This construction establishes a motion without requiring all the apices to travel in straight lines themselves. Their **bonds** stay straight.

The fixed-base realization space for each feasible profile is actually contractible. With the base free, an oriented tetrahedron is parametrized by a translation and an invertible 3-by-3 matrix of prescribed determinant sign. This parameter space retracts to SO(3) up to a choice of reference tetrahedron. The barycentric chart separates it as a product with the contractible logarithmic fibre. Thus each labelled full-space component has the homotopy type of SO(3). Factoring out proper rigid motions leaves a contractible component. This statement concerns labelled sites and does not take a further quotient by graph automorphisms.

## Which three pairwise observations can coexist?

For three apices A,B,C, let P=L(A,B), Q=L(B,C), R=L(A,C). In logarithmic coordinates the differences for A,C are the sum of the first two differences. Any corner low in both of the first comparisons is below every corner high in both. In particular, it is impossible to have P=Q={1,2} and R={3,4}, although each individual reading can occur.

* If P=Q, only R=P is possible. This gives six profiles.
* If P and Q are complementary, there are six possibilities for R, for each of six ordered choices of P,Q. This gives 36 profiles.
* If P and Q share one corner, R cannot contain the common high corner and omit the common low corner. Four of the six sets survive, for each of 24 ordered choices. This gives at most 96 profiles.

For sufficiency in the last two cases the [independent replay](../../validation/ring-chronology/check_four_pole_ring_motion.py) constructs every surviving profile. In each of the first two difference rows the final coordinate is zero and the others range from −3 to 3. The replay exponentiates the integer rows using base 2 and verifies the Cartesian drawing with segment-intersection tests. Thus 6+36+96=138 profiles exist for each orientation. Under S₄ on corners and S₃ on apices, permuting corners adjusts the orientation by the permutation sign, and reversing an apex pair complements its low set. Enumerating these actions gives the five classes and mirror decomposition above.

This solves a different local model on the same seven-site graph as the three-base majority-order test. Here only the three four-coordinate sites must remain strict. There the four three-spoke sites must stay off the common plane of their neighbours. Imposing both simultaneously gives a [different seven-site theorem](strict-seven-site-cage.md) with 1,248 labelled components and no self-mirror class after exchanges.
