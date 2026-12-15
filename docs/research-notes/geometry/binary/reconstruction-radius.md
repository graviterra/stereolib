# How far can a molecule move before a reconstruction order fails?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-binary.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean)

**A local criterion for arbitrary ring systems, including the limiting displacement** · 15 December 2026

[Lean entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean) · [Crystal structure](physical-cell.md) · [Angle certificates](angle-certificates.md) · [Decision and witness algorithm](README.md)

One local center can lose its three-dimensional rank while every generic height order still works. This happens in the [β-cyclodextrin calculation](physical-cell.md). The reason is a sign restriction. A dependence that blocks a height order must involve bonds **on one side of a plane through the center**. A center surrounded by its neighbors can be flat without such a dependence.

We derive the exact distance to failure, give a test at equality, and compute two distinct universal thresholds for ideal tetrahedral networks. The same local condition controls which extreme sites must carry a net force.

## Setup

Take a finite simple graph with positions $p_i\in\mathbb R^3$. At each site $i$ write $v_j=p_j-p_i$ for its incident vectors. Let each site move independently by a vector of norm at most $r\ge0$. The displacement of a shared atom must be the same in every test. Bond lengths may change. The graph, including all its ring intersections, stays fixed.

Visit sites from low to high in a direction with no ties. The order is regular if at each site the vectors to earlier neighbors are linearly independent. For a distinct-site drawing the [preceding theorem, prior ZIP](../../packages/universal-packing.zip) identifies three equivalent properties.

* All generic height orders are regular.
* At every site the incident vectors in each open half-space are independent.
* For every symmetric axial load, the positions of sites with nonzero net force have the same convex hull as the positions of all loaded endpoints.

To keep sites distinct for **every** allowed displacement we need and suffice to have $\|p_i-p_j\|>2r$ for all distinct labels. The rest of this note tests the second property. No initially obtuse assumption is used until the special cases.

## The sharp local test

Choose any center $i$ and **at most four neighbors**. Assign nonzero real coefficients $w_j$ of both signs to the chosen neighbors and zero elsewhere. Define
\[
 s=\sum_j w_j,\qquad T=\sum_j|w_j|+|s|,\qquad
 h=\frac{\sum_j w_j v_j}{T}.
\]
The coefficient at the center is $-s$. This last coefficient is why treating the bonds as independently movable vectors gives the wrong distance.

**Theorem.** For perturbations strictly smaller than $r$ at each site, every local half-space test survives exactly when $\|h\|\ge r$ for every such choice. For perturbations of size **at most** $r$, also perform the following test whenever $\|h\|=r$.

1. Put each participating neighbor at $p'_j=p_j-\operatorname{sign}(w_j)h$.
2. If $s\ne0$, put the center at $p'_i=p_i+\operatorname{sign}(s)h$. If $s=0$, allow it anywhere in its closed ball.
3. Reject if, for any allowed center in this step, there is a vector $d$ with $d\cdot(p'_j-p'_i)<0$ for **all** participating neighbors.

Together with the strict site-separation test this is necessary and sufficient for preserving distinctness and all generic orders. Replacing the orders by the force-hull equality gives the same criterion. [Open and closed cases](../../../../TetraStereo/Combinatorics/UniversalBinaryRadius.lean) · [Whole network](../../../../TetraStereo/Combinatorics/UniversalBinaryNetwork.lean)

**Proof.** A failure in an open half-space gives a dependence with both signs by applying its normal. If there are at least four rays on that side, any four have a dependence by dimension. Otherwise use the dependent family itself. [Small support](../../../../TetraStereo/Combinatorics/UniversalBinaryCircuit.lean)

Write $e_j$ for each site displacement. To make the proposed dependence true we need
\[
 Th=\sum_j w_j(-e_j)+s e_i .
\]
The triangle inequality forces $\|h\|\le r$ in the closed case and strict inequality in the open case. At equality every term of nonzero coefficient must spend the full budget in the specified direction. Taking the scalar product with $h$ proves this term by term. At $r=0$ all displacements already vanish. Conversely the listed moves give the dependence exactly. The open-side test then decides whether it obstructs an order. [Equality proof](../../../../TetraStereo/Combinatorics/UniversalBinaryRadiusTouch.lean)

The subtle case is $\|h\|<r$. Use the same shifts first. We have the desired dependence and some unused budget, but the rays may surround their center. There are positive numbers $a_j$ with $\sum w_j a_j=0$, because the coefficients have both signs. Pick a pivot coefficient. Try to prescribe the readings $-a_j$ on the other rays by choosing a normal. If successful the pivot reading follows from the dependence. Otherwise the linear map from three-dimensional normals to at most three readings is not surjective, hence has a nonzero kernel. A unit vector in that kernel is orthogonal to all the rays including the pivot. Change each ray by an arbitrarily small common factor times $-a_j$ in this direction. The dependence survives and all readings become strictly negative. Each changed ray can be implemented by moving its own endpoint. This proves the converse. ∎ [Lean perturbation lemma](../../../../TetraStereo/Combinatorics/UniversalBinaryMixed.lean)

### How to compute the infimum using only convex hulls

Separate the positive and negative coefficients on the neighbors **and center**. Each sign has total mass $T/2$. Normalizing each group gives two convex averages whose difference is $2h$. Conversely any convex weights on the two sides with a neighbor of positive weight on each side give such a relation. Weights equal to zero can be approximated by strictly positive weights on each side. Thus we can minimize over closed hulls when computing an infimum. This gives the [two-hull formula and a distinct-site construction](physical-cell.md). The closed-ball test above resolves the extra question of attainment. This conversion between formulations is a written argument.

## Which drawings have any positive tolerance?

Here is a consequence of the theorem. At each site exactly one of the following must hold for a drawing with distinct sites to have some positive tolerance.

* Its incident vectors are independent.
* They have just one independent relation, with **strictly positive coefficients on every neighbor** after choosing its overall sign.

Equivalently, each star admits an inner product of its own making all its pairwise angles strictly obtuse. Here this means negative inner products and includes an antiparallel pair. These metrics are auxiliary and may differ between sites. A positive tolerance in any such metric gives some positive Euclidean tolerance by continuity and finiteness. The half-space criterion is unchanged by invertible linear maps.

**Proof of necessity.** Choose a basis of incident vectors. Each extra vector, together with the basis, gives a relation on at most four rays. A positive coordinate in the basis expansion gives mixed signs and zero margin. A zero coordinate, in the absence of positive coordinates, leaves an unused basis ray. Give that ray a tiny coefficient of the opposite sign. The margin tends to zero. Thus every extra vector has all coordinates strictly negative. Two such vectors would give a mixed relation using both of them and at most two basis vectors, by subtracting positive multiples to cancel one basis coordinate. This leaves at most one extra vector.

**Sufficiency.** An independent set of at most three vectors can be sent to linearly independent directions with pairwise negative dot products. For a unique positive relation, scale each vector by its coefficient. The resulting vectors sum to zero and have no other independent relation. They can be carried to the vertices of a centered regular simplex in their span. Positive rescaling preserves the signs of dot products. In either case pull the metric back to the original space. Strict inequalities persist on a neighborhood, proving the claim. This classification is on paper. In particular a site with five or more neighbors has zero tolerance, even when the unperturbed test succeeds.

## Two thresholds for ideal tetrahedral networks

Assume all bonds have unit length, every pair of incident vectors has dot product $-1/3$, some center has four neighbors and all site distances exceed $1/3$. Then

| Property required at every allowed displacement | Exact allowed radii |
|---|---|
| Distinct sites and all angles strictly obtuse | $0\le r<(3-2\sqrt2)/\sqrt3$ (upper endpoint $0.0990576\ldots$) |
| Distinct sites and every generic height order regular | $0\le r\le1/6$ |
| Distinct sites and the force-hull equality for every load | $0\le r\le1/6$ |

The [two thresholds and their endpoints](../../../../TetraStereo/Combinatorics/UniversalBinaryTetraAngle.lean) follow from the [equal-arm identity](angle-certificates.md) and the spare neighbor argument below. To see the order threshold, for a strictly obtuse star take any convex average $y$ of neighbors with at least one neighbor $k$ omitted. Put the center at the origin. For a mixed relation, the average on the opposite side uses at least one remaining neighbor and possibly the center, giving strictly negative inner product with $y$. Its distance from $y$ is therefore strictly greater than $\|y\|$. Conversely, arbitrarily small weight on the extra neighbor approaches the distance $\|y\|$. [Lean proves the reduction](../../../../TetraStereo/Combinatorics/UniversalBinaryNetwork.lean) including the endpoint.

For the ideal star, $v_k\cdot y=-1/3$. Cauchy–Schwarz gives $\|y\|\ge1/3$. At a four-neighbor star the average of any three has norm exactly $1/3$. Divide by two. **The endpoint is safe.** A slightly larger radius permits failure. [Tetrahedral proof](../../../../TetraStereo/Combinatorics/UniversalBinaryTetra.lean)

### Examples at every positive cycle rank

Here is a written construction showing that the hypotheses are inhabited for arbitrarily many rings. Divide all the following integer coordinates by $\sqrt3$. Use the six-cycle
\[
 (0,0,0),\ (1,1,1),\ (0,2,2),\ (-1,3,1),\ (-2,2,0),\ (-1,1,-1).
\]
Make $m\ge1$ copies at successive translations by $(0,4,0)$. Join the fourth vertex of each copy to the first vertex of the next. Add terminal neighbors $(1,-1,-1)$ and $(-1,-1,1)$ to the first origin. The connected graph has $6m+2$ vertices and $7m+1$ edges, hence cycle rank $m$.

Every incident direction before scaling is a sign triple, with the same sign product at a given site. Different such triples differ in two coordinates. This gives the required dot product and bond length. The height layers of consecutive copies are disjoint and the two terminal sites sit below the first layer. Distinct integer triples give at least $1/\sqrt3$ separation after scaling. In fact every triple has all coordinates of the same parity, so all distinct sites are at least one apart. The first origin has four neighbors. These examples are ideal bar frameworks. They provide no prediction of molecular strain or experimental stability.
