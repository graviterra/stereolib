# A third invariant for bicyclo[1.1.1]pentane with two strict bridgeheads

Two strict tetrahedral bridgeheads can have identical local signs in two embeddings without allowing a motion between them. This occurs already in the five-carbon skeleton of bicyclo[1.1.1]pentane. The classification below is exact in a model with straight, freely variable bonds, zero thickness, and continuous strict tetrahedral containment at both bridgeheads. The computed geometries are mathematical models. No energy calculation or experimental evidence for the same-side conformations is claimed.

## A counterexample with one isotope

The three [coordinate records](data/marked-bicyclopentane/) include all five carbons and eight hydrogens. One bridgehead carries carbon-13. In the [outer](data/marked-bicyclopentane/labelled-outer.json) and [inner](data/marked-bicyclopentane/labelled-inner.json) records, the two bridgeheads are on the same side of the plane of the three bridging carbons. The labelled bridgehead alternately lies outside or inside the tetrahedron formed by the other bridgehead and the three bridging carbons. Both records have the same local signs at the two bridgeheads. Their full Standard InChIs agree, including the stereochemical and isotope layers. Their key is `MKCBRYIXFFGIKN-CLVNALKDSA-N`. No atom receives an RDKit CIP descriptor.

These embeddings cannot interconvert while the two strict bridgeheads and their chemical identities are preserved. Removing the isotope distinction permits the interchange of the bridgeheads and identifies this pair. As a positive control, InChI *does* distinguish the [opposite-side record](data/marked-bicyclopentane/opposite-sides.json) from the other two, recording `/t4-,5+` in place of `/t4-,5-`.

The chemical context is established [in–out isomerism, as defined by IUPAC](https://goldbook.iupac.org/terms/view/I03055), in cages whose bridges are long enough to accommodate inward-pointing substituents. In [macrobicyclic diphosphines](https://doi.org/10.1039/D2SC04724A), experiments demonstrate homeomorphic isomerization with long, flexible bridges. The present median criterion concerns exactly two straight edges per bridge. It supplies neither an in/out assignment under IUPAC rules nor a barrier for the experimentally studied long-bridge systems.

## Classification with a fixed atom correspondence

Call the bridgeheads A and B and fix an ordering of the three bridging atoms $U_1,U_2,U_3$. Each hub is joined to all three bridges and there is no A–B bond. Strictness at A makes $A,U_1,U_2,U_3$ an affine frame. Write

\[
B=hA+b_1U_1+b_2U_2+b_3U_3,\qquad h+b_1+b_2+b_3=1.
\]

Here $h$ is the ratio of the signed heights of B and A above the bridge plane. It is nonzero by strictness at B. The two ordered local determinants have ratio $h$. For $h<0$, the two stars lie on opposite sides of the bridge plane and are always embedded. Their normalized coordinate domain $\sum b_i>1$ is a single open half-space.

For $h>0$, **the embedding criterion is exactly $\operatorname{median}(b_1,b_2,b_3)\ne0$**. To see why, compare the disjoint edges $AU_i$ and $BU_j$ with $i\ne j$ and remaining index $k$. Equating $(1-t)A+tU_i$ to $(1-s)B+sU_j$ in the affine frame forces $s<1$, $b_k=0$, $t=(1-s)b_i$, and $s=-(1-s)b_j$. Conversely, if $b_k=0$ and $b_i\ge0\ge b_j$, then

\[
s=\frac{-b_j}{1-b_j},\qquad t=\frac{b_i}{1-b_j}
\]

are in $[0,1)$ since $h=1-b_i-b_j>0$. This gives an actual contact. These cases over all ordered pairs are precisely the triples with median zero. The affine frames at each hub exclude overlaps within either star. If the two edges sharing a bridge overlap on the same ray, one contains the other hub, which also meets a disjoint spoke there. Coincident hubs are covered by the same criterion.

The [standalone Lean proof](../../validation/ring-chronology/MarkedBicyclopentane.lean) verifies the spoke-contact equivalence, its union over all six ordered spoke pairs, and the majority and height inequalities used in the following contraction. The affine-frame reduction and passage to full molecular graphs are proved in prose.

**Sufficiency for motion follows from a contraction.** With $h>0$, the domain is $\sum b_i<1$. A positive median means at least two entries are positive. Interpolate linearly to $(1/6,1/6,1/6)$. Those two entries stay positive, and the sum remains below one. For a negative median the same argument works with $(-1/6,-1/6,-1/6)$. Thus each sign region is star-shaped. It is unnecessary to keep either hub inside or outside the other tetrahedron along the path. The median remains meaningful even when neither hub lies inside.

An oriented affine frame itself can move to any other frame of the same orientation, since the positive-determinant general linear group is path connected. Consequently there are exactly **six** classes for ordered vertices. Each opposite-side pair of determinant signs has one class. Each same-side pair has two. All occur in the examples and their reflections. The [2-core theorem](tetrahedral-ring-core.md) extends this statement to arbitrary attached trees with the prescribed tetrahedral hands under one fixed atom correspondence.

## Releasing just one bridgehead

Keep A strict and allow B to cross the bridge plane. Both formerly separate same-side regions can now reach the opposite-side half-space. From the positive standard point move linearly to $(2/3,2/3,2/3)$. The passage through $h=0$ places B at the centroid of the bridge triangle. From the negative standard point keep the last two coordinates at $-1/6$ and raise the first to 2. The crossing now occurs at $(4/3,-1/6,-1/6)$. In both cases the median keeps its sign up to the crossing. At the crossing, B is off every line through a pair of bridge atoms, so its three planar spokes intersect only at B. The three A spokes reach the plane only at the bridges. Once $h<0$ the half-space is convex. Any other initially embedded drawing at $h=0$ can first be perturbed into that half-space by openness of embedding. Hence, with A alone strict, each fixed orientation of its frame gives a single labelled component. Exchanging the roles proves the same assertion when only B is strict.

## What survives molecular symmetry?

Permuting the three bridges multiplies both determinants by the permutation sign and preserves the median. Exchanging the hubs swaps the two local signs. It replaces the three coefficients by $-b_i/h$, flipping the median in the same-side case. Spatial reflection reverses both ordered determinant signs and preserves the median. Thus an unlabelled skeleton with two designated bridgeheads has **two** classes, same side and opposite sides. With just one isotopically distinguished bridgehead it has **three**. The [classifier](../../tools/marked_bicyclopentane.py) considers only atom correspondences that simultaneously respect the whole chemical graph, its endpoint markings and its geometric class.

The [focused replay](../../validation/ring-chronology/check_marked_bicyclopentane.py) checks all six classes, the isotope collision and positive control, arbitrary atom renumbering, and the affine criterion against independent segment-intersection tests on an exact rational grid.
