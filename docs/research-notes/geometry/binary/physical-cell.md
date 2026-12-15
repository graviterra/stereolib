# When does a ring stop admitting every reconstruction order?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-binary.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean)

**Four displacement thresholds on β-cyclodextrin** · TetraStereo research note · 15 December 2026

[Order thresholds](reconstruction-radius.md) · [Exact cell audit](../../../../tools/ring_cell_audit.py) · [Boundary drawings](../../../../validation/test_ring_cell_audit.py) · [Height-order criterion, prior ZIP](../../packages/universal-packing.zip)

A crystal structure lets us ask how far every atom would have to move before a geometric inference could fail. We allow each site to move **independently by at most $r$ in Euclidean norm**. Moving a shared atom changes all its bonds together. The graph is fixed, including after the simple distance rule that recovers it from the original coordinates breaks down. Bond lengths can vary.

For 77 heavy atoms of the host in [Seidel and Koleva, *β-Cyclodextrin 10.41-hydrate*, Acta Cryst. E 65 (2009), o3162–o3163](https://journals.iucr.org/e/issues/2009/12/00/tk2569/), the four events occur at different places and on different scales.

| First event | Limiting atoms in the CIF | Open interval for the critical $r$ in Å |
|---|---|---|
| One angle reaches 90° | O34–C41–C42 | (0.1127091112, 0.1127091113) |
| A distance cutoff of 2 Å can lose the graph | O9, O13 | (0.1566369830, 0.1566369831) |
| All the incident vectors at one site become dependent | C26 facing C25, O21 and C27 | (0.2249124318, 0.2249124319) |
| Some generic height order can cease to be regular | C1 facing O4 and O8, with C2 on the other side | (0.3952337976, 0.3952337977) |

The intervals enclose **infima**. The first and third are attained. For an edge rule using distances strictly below 2 Å, the nonedge in row two has to move strictly past equality. In the last row even at equality every generic order remains regular. The exact test supplies a failing drawing arbitrarily close above it.

These decimal places measure the resolution of a calculation on specified inputs. They are not experimental precision. The intervals hold separately for the printed central values and the rounded rational export. Below we give wider guarantees allowing simultaneous perturbations of the deposited parameters. These are tests of geometry, with no inference about energies, actual conformational pathways or experimental populations.

## A distance between convex hulls gives the exact robustness radius

Let a finite simple graph be drawn at distinct points of $\mathbb R^3$. The star of $i$ consists of its center $i$ and neighbors $N_i$. Visit sites in increasing order of a linear height without ties. An order is regular when the rays to earlier neighbors at each step are linearly independent. A failure for some height is equivalent to a dependent set of incident rays in a common open half-space. One direction follows by taking the earlier rays. For the other, a small tilt keeps the strict inequalities and removes ties.

**Theorem.** For each center choose a set $K$ of two, three or four of its neighbors. Partition $\{i\}\cup K$ into $A,B$ so each side contains a neighbor. The center can be on either side. Then the infimum displacement to a distinct-site drawing with some irregular height order is
\[
 \boxed{\quad R_{\rm order}=\tfrac12\min_{i,K,A,B}
     \operatorname{dist}\big(\operatorname{conv}p(A),\operatorname{conv}p(B)\big).\quad}
\]
An empty minimum is infinity. The hulls are closed, with zero weights permitted. No valence, angle, cycle or generic-position restriction on the original drawing is required.

**Lower bound.** In any failure take a minimally dependent subset of rays in one open half-space. Its size is between two and four by distinctness and dimension. The dependence has both signs, since some linear functional is positive on all rays. Add the center with coefficient the negative of the coefficient sum. The result is an affine dependence on positions, with a neighbor on each side. Put the center on either side if its coefficient vanishes. Normalize positive and negative coefficients to convex weights by dividing by the common mass. The two weighted points coincide after displacement. Each weighted point moved at most $r$, so the original hulls were within $2r$.

**Upper bound.** For $r$ strictly above the displayed minimum choose the partition and two convex combinations with distance below $2r$. Make every weight positive by mixing in small uniform weights on each side. Strict slack permits this. Translate each group by half the vector toward the other weighted point. The signed weights now give an affine dependence whose center coefficient is nonzero and whose neighbor coefficients have both signs.

Write $k=|K|$. Hold the new center fixed. Perturb $k-1\le3$ rays as little as needed to make them independent, then solve the dependence for the last ray. This changes it arbitrarily little because its coefficient is nonzero. Such independent perturbations exist by choosing each ray outside the proper span of its predecessors. Keep all changes within the strict displacement slack. The selected rays now have just the prescribed dependence up to scale. They are nonzero and pairwise different. For $k>2$ any equality would give a smaller dependence. For $k=2$ equal rays would force zero center coefficient. Any extraneous coincidences with other sites can be removed by arbitrarily small changes of those other sites.

Finally, assign strictly positive numbers to all $k$ rays with signed weighted sum zero. For example give each sign class a constant equal to the total absolute weight of the opposite class. The assignments extend to a linear functional since they respect the unique dependence. This realizes a failure in an open half-space and proves the upper bound. ∎

The geometric input is local. The output controls **every** height order simultaneously on the entire graph. It also gives the distance to failure of the equivalent force-hull condition in the [companion note, prior ZIP](../../packages/universal-packing.zip). This radius concerns reconstruction regularity. A bad order need not imply an impossible graph.

### Why flattening a local tetrahedron can leave every order regular

Suppose every incident pair has strictly negative dot product in the original drawing. We call this strictly obtuse and allow antiparallel rays. Place a center at the origin and write $v_j$ for the rays. Let $A$ be the side containing the center. For $x\in\operatorname{conv}p(A)$ and $y\in\operatorname{conv}p(B)$ we have $x\cdot y\le0$. Hence $\|x-y\|\ge\|y\|$, with strict inequality if the convex weight of any neighbor on side $A$ is positive. The closest point on that side can be taken to be the center. Consequently
\[
  R_{\rm order}=\tfrac12 \min_i
    \min_{1\le |B|\le\min(3,|N_i|-1)}
       \operatorname{dist}(0,\operatorname{conv}\{v_j:j\in B\}).
\]
Every subset $B\subseteq N_i$ in this minimum leaves at least one **spare** neighbor. Conversely, any such nonempty $B$ of size at most three gives an allowed partition by putting the center and one spare on side $A$. In an actual mixed dependence some neighbor on side $A$ must have positive convex weight after normalization. The strict inequality just proved therefore rules out failure at the limiting radius.

For loss of independence of all rays at a center, the same normalization allows a singleton center on one side. For the independent stars of size at most three used here this gives
\[
  R_{\rm rank}=\tfrac12\min_{i:N_i\ne\varnothing}
     \operatorname{dist}(0,\operatorname{conv}\{v_j:j\in N_i\}).
\]
For attainment move the center and the neighbors toward one another by half the vector to the closest convex combination. This argument permits coincidences in general. In the host, separation is guaranteed far past the first loss of rank.

Adding rays can only decrease the distance, so use the largest allowed subsets. In an independent strictly obtuse star the closest convex combination of any subset uses all its rays. Otherwise adding a small weight on an omitted ray $z$ decreases the squared norm at the candidate $y$, since $y\cdot(z-y)<0$. We can therefore compute the altitude to the entire affine span. With one ray take its length. For two take $\|u\times v\|/\|u-v\|$. For three take $|\det(u,v,w)|/\|(v-u)\times(w-u)\|$.

At the first rank loss C26 lies in the interior of the triangle of its three heavy neighbors. The resulting positive dependence cannot occur inside one open half-space. The later limit at C1 puts the center exactly between O4 and O8. The [rational tests](../../../../validation/test_ring_cell_audit.py) replay both boundary drawings. Giving the spare C2 a weight of $10^{-11}$ in the second construction produces a mixed dependence and a verified failure below $0.3952337977$ Å. The example illustrates why substituting full-star rank for the half-space test would give a different robustness radius.

## The first right angle

This is a separate optimization because moving the center changes both incident vectors. Put $u,v$ for the original rays, $S=u+v$, $D=u-v$. Let $e_i$ be the center displacement and $e_j,e_k$ the endpoint displacements. Write $U=u+e_j-e_i$, $V=v+e_k-e_i$. Strict obtuseness is equivalent to $\|U+V\|<\|U-V\|$.

**A quick bound.** By the triangle inequality and the parallelogram identity,
\[
  \|U+V\|-\|U-V\|\le \|S\|-\|D\|+(2+2\sqrt2)r.
\]
Indeed the center contributes at most $2r$ and the two quantities $\|e_j+e_k\|,\|e_j-e_k\|$ have squared sum at most $4r^2$. For equal arm lengths $S\perp D$. Let $q,t$ be unit vectors along $S,D$ respectively, choosing $q\perp t$ if $S=0$. Take $e_i=-rq$, $e_j=r(q-t)/\sqrt2$ and $e_k=r(q+t)/\sqrt2$. These attain equality through the first right angle. The bound also settles the other 125 host angles up to $r=0.113$ Å on the central and rounded inputs.

**Sharper certificate for unequal arms.** Fix any $t$ with $\|t\|\le1$ and $a,b>0$. Take a unit vector $q$ in the direction of $U+V$, arbitrary if that sum vanishes. Using $t$ to bound $\|U-V\|$ from below gives
\[
 \|U+V\|-\|U-V\|
 \le q\cdot S-t\cdot D+r(2+\|q-t\|+\|q+t\|).
\]
Bound $\|q-t\|$ by $(1+\|t\|^2+a^2-2q\cdot t)/(2a)$ using a square, and similarly bound $\|q+t\|$ with $b$. Maximizing the remaining linear term in $q$ gives the upper bound
\[
 \|S+r(1/b-1/a)t\|-t\cdot D+
 r\left(2+\frac{1+\|t\|^2+a^2}{2a}
          +\frac{1+\|t\|^2+b^2}{2b}\right).
\]
For C41 with first endpoint O34 and second endpoint C42, the audit substitutes
\[
 t=10^{-14}(-94673677355713,26847282653818,17779714003670),
 \qquad a=1.450208301,\quad b=1.377278433 .
\]
It checks strict negativity at the lower endpoint of the first row. Three explicit rational shifts at the upper endpoint give a positive dot product. A continuous interpolation reaches zero strictly earlier. The returned report includes those shifts. Their derivation need not be trusted.

### An exact one-variable formula

For any strictly obtuse pair, let $l=\|u\|$, $m=\|v\|$ and $E=\angle(u,v)-\pi/2$. Define
\[
 F(c,d)=
 \begin{cases}
  \max(c,d)/2&\min(c,d)\le\max(c,d)/2,\\
  c+d-\sqrt{2cd}&\text{otherwise}.
 \end{cases}
\]
This is the least $r$ with $(c-r)_+^2+(d-r)_+^2\le r^2$, as follows by separating the cases of one or two positive residuals. The first radius admitting a nonnegative dot product in three dimensions is
\[
 \boxed{\min_{0\le\phi\le E} F\big(l\sin\phi,m\sin(E-\phi)\big).}
\]

**Construction.** In the original plane choose orthogonal unit directions $z,w$ such that $u=l\cos\phi\,z-cw$ and $v=m\cos(E-\phi)\,w-dz$ with $c,d$ as in the formula. Any containing plane works in the collinear case. Move the center by $-(c-r)_+w-(d-r)_+z$ and the endpoints by $\min(c,r)w$ and $\min(d,r)z$. The new rays are along $z,w$ and have zero dot product.

**Necessity.** A first radius exists by compactness of bounded displacements. It is strictly below $\min(l,m)/2$. For $E<\pi/2$ take an endpoint of the interval putting the entire excess on the shorter arm. For $E=\pi/2$ move slightly inward from that endpoint, leaving the smaller residual argument less than half the larger. Both constructions give the stated strict bound. The new rays at the first radius are therefore nonzero. No positive dot product is possible there, since scaling down the displacements slightly would preserve positivity. Thus $U=A z$ and $V=B w$ for positive $A,B$ and orthogonal unit vectors $z,w$.

Maximization of the dot product with either endpoint free forces $e_j=rw$ and $e_k=rz$. Its derivative in the center displacement is $-(U+V)$. A maximum over the ball must maximize this linear functional as well, by the directional derivative on each segment to another point of the ball. Hence $e_i=-r q$ with $q=(U+V)/L$ and $L=\|U+V\|$. Trying the opposite center displacement gives dot product $-2r(L-2r)\le0$, so $L\ge2r$.

Rearranging gives $u=A(1-r/L)z-r(1+B/L)w$ and $v=B(1-r/L)w-r(1+A/L)z$. Both original rays lie in the new plane, each with positive direct component and negative cross component. Let $\alpha,\beta\in(0,\pi/2)$ be the offsets of the original rays from $z,w$. The triangle inequality for angular distance gives $E\le\alpha+\beta$, even if the directed angle wraps past $\pi$. The cross magnitudes $c=l\sin\alpha$ and $d=m\sin\beta$ both exceed $r$ and satisfy $(c-r)^2+(d-r)^2=r^2$, so $F(c,d)=r$. Choose $\phi=\max(0,E-\beta)$. Then $\phi\le\alpha$ and $0\le E-\phi\le\beta$. The defining inequality makes $F$ nondecreasing in each argument, hence $F(l\sin\phi,m\sin(E-\phi))\le r$. Together with the construction this proves equality. ∎

### One quartic selects the minimizing angle

**Written result.** The minimum above can be evaluated by isolating a single root in $(1,2)$. Put
\[
 g=-u\cdot v=lm\sin E>0,\qquad h=\|u\times v\|=lm\cos E\ge0 .
\]
For $0<\phi<E$ set $c=l\sin\phi$, $d=m\sin(E-\phi)$ and $k=\sqrt{2c/d}$. As $\phi$ increases, $k$ rises strictly from zero to infinity. For $k\le1$ the objective $d/2$ decreases, and for $k\ge2$ the objective $c/2$ increases. It suffices to minimize on $[1,2]$.

Sine subtraction gives $l^2 d+hc=lg\cos\phi$. Squaring and using $g^2+h^2=l^2m^2$ yields
\[
 l^2d^2+2hcd+m^2c^2=g^2 .
\]
Substitute $c=k^2d/2$ and write $D(k)=4l^2+4hk^2+m^2k^4$. Then $d=2g/\sqrt{D(k)}$. On $1\le k\le2$ the middle expression for $F$ applies, including equality at either endpoint, so
\[
 r(k)=\frac{g(k^2-2k+2)}{\sqrt{D(k)}},\qquad
 r'(k)=\frac{2g}{D(k)^{3/2}}P(k),
\]
where
\[
 \boxed{P(k)=4l^2(k-1)+2hk(k^2-2)+m^2k^3(k-2).}
\]
The endpoint values are $P(1)=-2h-m^2<0$ and $P(2)=4l^2+8h>0$. Moreover $P''(k)=12hk+12m^2k(k-1)>0$ throughout $(1,2)$, including when the original rays are antiparallel and $h=0$. A root in this interval has positive secant slope from $1$, so strict convexity forces $P$ to increase thereafter. There is exactly one root $k_*$, and $r$ decreases before it and increases after it. Thus the first right angle occurs at radius $r(k_*)$. For equal lengths $k_*=\sqrt2$, recovering the quick bound. ∎

The numerical bracket in the table uses the direct certificates, independently of this minimization formula.

## From the crystal cell to a rational witness

The input is [the deposited structure, data block I](https://doi.org/10.1107/S160053680904865X), checked against its SHA-256 digest. We use the connected component of C1 in the unprimed heavy-atom bond records with no symmetry translation. The O5 and C6 positions have occupancy 0.917. Water, hydrogen, the minor split positions and neighboring cells are outside this model. The 42 carbon and 35 oxygen sites have 84 edges, hence $84-77+1=8$ independent cycles. The 35 ordered neighbor triples are geometric observations. Neighbor order is increasing zero-based index in the existing fixture. It is independent of CIP priority.

The monoclinic cell has $\alpha=\gamma=90^\circ$, $\beta=110.630(2)^\circ$ and lengths $a=20.8353(4)$, $b=9.93970(10)$ and $c=15.2043(3)$ Å. For fractional coordinates $(u,v,w)$ use
\[
   (au+cw\cos\beta,\; bv,\; cw\sin\beta).
\]
This changes the metric from the auxiliary Euclidean calculation on fractional triples. The transformation has positive determinant so it preserves the ordered local signs. In the physical metric all 84 bond lengths from the printed central values agree with the printed bond table within $0.001$ Å.

The audit computes rational enclosures using $\pi=16\arctan(1/5)-4\arctan(1/239)$ and alternating remainders. For $t=\beta-\pi/2$ in radians it evaluates $-\sin t,\cos t$ at the appropriate endpoints since both decrease on $[0,1]$. The script keeps exact rational arithmetic with outward rounding. It rounds the central coordinate boxes separately for the star checker and proves a per-component error at most $10^{-12}$ Å. A rational approximation is sufficient for the independent boundary drawings. All numerical thresholds are also checked directly on the central enclosures.

**Sensitivity.** Vary the 231 fractional coordinates and four free cell parameters independently by one printed standard uncertainty in both directions. This deliberately includes combinations that might be correlated in refinement. It gives no joint probability or confidence level. The rounded witness lies inside the resulting Cartesian boxes.

| Certified bound | Printed central inputs | Simultaneous box and rational witness |
|---|---:|---:|
| Bond length range, Å | [1.394626, 1.538537] | [1.387265, 1.547791] |
| Minimum among 2,842 nonbonded distances, Å | ≥ 2.313273 | ≥ 2.307819 |
| Gap between nonincident segments, Å | ≥ 0.872602 | ≥ 0.852453 |
| Largest of 126 incident dot products, Å² | ≤ −0.562075 | ≤ −0.537702 |
| Smallest of 35 absolute determinants, Å³ | ≥ 2.279142 | ≥ 2.229439 |

The cutoff calculation tests every pair. For a pair at distance $d$, the distance changes by at most $2r$, attainable toward the 2 Å threshold by opposite shifts along the line. The limiting radius is $\min |d-2|/2$. The first nonedge to reach the cutoff is O9 with O13. No transfer of this edge rule to a different molecule is implied.

To bound the distance between points on nonincident segments, take independent random endpoints with means at the two points. The expected squared distance is at least the global minimum squared site separation and equals the squared distance of the means plus two variances each at most $L^2/4$, where $L$ bounds the bond lengths. This proves the gap row. Moving every site by at most $r$ moves every point of a segment by at most $r$. In particular distinct sites and disjoint nonincident edges persist even for $r=0.4$ Å added to the uncertainty box.

For every input in the simultaneous box, the quick parallelogram bound keeps **all 126 bends** strictly obtuse up to an additional $0.108$ Å of arbitrary movement per site. Up to $0.113$ Å the cutoff, 35 signs and independence of each full star are guaranteed. For each triple, multilinearity bounds the determinant change by $(L+2r)^3-L^3$ since each arm changes by at most $2r$. For two-arm centers the analogous cross-product bound is $(L+2r)^2-L^2$. Both are checked against lower bounds from the boxes. The first right angle on the central drawing therefore need not threaten any of these other properties.

## Checking the 126 angles with rational certificates

The [three-multiplier theorem](angle-certificates.md) provides an independent way to verify strict obtuseness. The [certificate generator](../../../../tools/ring_bend_certificate.py) uses the quartic above to propose rational multipliers for the rounded rational drawing. It uses floating point only for proposals. The [saved triples](bends.json) replay using exact arithmetic on the Gram data. At $r=0.1127091112$ Å, all 126 pass. At $0.1127091113$ Å, the same triples certify the other 125 and leave C41 unresolved. The explicit displacement in the cell audit establishes failure at the upper radius.

The [Boolean check in Lean](../../../../TetraStereo/Combinatorics/UniversalBinaryStressCircuit.lean) uses seven inputs and a fixed 83-node polynomial formula. It proves equivalence to the arithmetic criterion. The application to the CIF uses Python. Each [independent elimination test](../../../../validation/test_ring_bend_certificate.py) also checks the sign by completing the square in three variables for each Cartesian axis.

## Reproduction and evidence

Run from the repository or extracted project root. The audit uses only Python's standard library. The default input is `output/six-vertex-manuscript/all-views/chemistry/e-65-o3162-sup1.cif`. Tests compare site ordering against `structures/cyclodextrin-host-input.json` in that folder.

~~~sh
python3 -B tools/ring_cell_audit.py
python3 -B -m unittest validation.test_ring_cell_audit validation.test_ring_bend_certificate
python3 -B tools/ring_bend_certificate.py --verify output/six-vertex-manuscript/universal-binary/bends.json
python3 -B tools/ring_cell_audit.py --witness | python3 -B tools/ring_star_audit.py /dev/stdin
~~~

The rational drawing passes the local test with 32 one-anchor steps, 26 two-anchor steps and 19 free sites. The order concerns the supplied heavy-atom graph. The nominal metric and simultaneous box are supported by exact interval arithmetic. The hull formulation and the angular minimization argument are written proofs. Lean verifies the [signed coefficient criterion](../../../../TetraStereo/Combinatorics/UniversalBinaryRadius.lean) and its [strictly obtuse specialization](../../../../TetraStereo/Combinatorics/UniversalBinaryNetwork.lean). The [companion theorem, prior ZIP](../../packages/universal-packing.zip) establishes the relation between a given drawing's half-space condition and its height orders. The archived computation treats the published positions as inputs and does not infer an unknown structure from chemistry alone. No historical priority is claimed.
