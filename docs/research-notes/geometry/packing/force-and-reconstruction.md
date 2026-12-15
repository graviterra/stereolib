# Where a force must show up

[Geometry studies](../) · [Download the ZIP](../../packages/universal-packing.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean)

**A local test for reconstructing every ring together** · TetraStereo research note · 15 December 2026

[Lean entry point](../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean) · [Rational test](../../../../tools/ring_star_audit.py) · [Fifteen-site cage](README.md) · [Reproduction package](replay.md)

Take a drawing of a finite network of bonds in three dimensions. Pull or push along any subset of the bonds. At some sites these forces can cancel. Can cancellation hide an entire extreme corner of the loaded network?

The answer is tied to reconstructing the drawing one atom at a time. The same local test characterizes both problems. **It works across arbitrary ring intersections.** No choice of a cycle basis, preferred ring or cut is involved. The input to the test includes the positions of the atoms.

## Three equivalent statements

Let $G$ be a finite simple graph and $p$ an injective placement in $\mathbb R^3$. Write $v_{ij}=p_j-p_i$ for each incident displacement. A height direction $d$ is generic if all $d\cdot p_i$ are distinct. Visit sites from lowest to highest. Call an order regular at $p$ when, at each site, the displacements to neighbors already visited are linearly independent.

An axial load is any symmetric real array $w_{ij}$ supported on the edges. Its net force at $i$ is $f_i=\sum_j w_{ij}v_{ij}$. The coefficient absorbs the conversion from a direction vector to a unit vector. Define $S$ as the sites incident to a nonzero load and $T$ as the sites where $f_i\ne0$.

**Theorem 1.** The following statements are equivalent for this drawing.

1. For every site and every open half-space through that site, the incident displacements in that half-space are linearly independent.
2. Every generic height direction gives a regular order.
3. For every axial load, $\operatorname{conv}(p(S))=\operatorname{conv}(p(T))$.

[Lean proves the equivalence](../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean) by joining [the ordering criterion](../../../../TetraStereo/Combinatorics/UniversalPackingHeight.lean) with [the force criterion](../../../../TetraStereo/Combinatorics/UniversalPackingStressLocalHull.lean). The graph record includes squared lengths. No length hypotheses are used in this equivalence.

**Proof.** The earlier neighbors lie strictly on the lower side of one plane. This gives 1 ⇒ 2. Conversely, a dependence on one open side survives a small change of normal that removes every height tie. There are finitely many nonzero displacements and the inequalities on the dependence are strict. This gives a bad order. [Perturbation lemma](../../../../TetraStereo/Combinatorics/UniversalPackingStressLocalTilt.lean)

For 1 ⇒ 3 take any linear functional. Among loaded endpoints on its maximum face, use a second generic height to select a unique site. A sufficiently small tilt of the first functional selects that same site alone. All of its loaded neighbors are strictly lower. Independence forbids balance there. Thus the two sets have equal maxima in every direction, which proves equality of the hulls. Only symmetry of the support was needed here. Empty support gives two empty hulls.

For 3 ⇒ 1 suppose a set of incident vectors on one side of a plane is dependent. Put the coefficients of the dependence on just those edges, at both ends. The center has zero net force and is the unique highest loaded endpoint for a suitable choice of normal. No convex combination of the remaining sites reaches its height. This violates 3. ∎

For a drawing satisfying these conditions, a symmetric load balancing at every site must vanish. Any two assignments with the same forces are equal by subtraction. These statements concern edge forces in an ideal bar framework. The joints may still move. For the mechanics terminology see [Erickson on equilibrium stress and Maxwell–Cremona](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/12a-Maxwell-Cremona.html).

## A finite test, including acute angles

There is no need to sample planes. At each site choose **any** maximal independent subset of its incident vectors. Use those vectors as a basis of their span. Express the others as columns of coefficients. The local condition holds exactly when

* every additional column has only nonpositive entries, and
* no two additional columns are nonzero in the same row.

Here is a proof of the finite test. If one column has a positive coefficient, assign a linear functional a large positive value on that basis vector and value one on all other basis vectors. The column and the basis form a dependent set with positive evaluations. If two nonpositive columns share a negative row, assign that basis vector a sufficiently negative value and the other basis vectors value one. Both extra columns have positive evaluation. They and the other basis vectors outnumber the dimension of the span. Extend the functional to ambient space in either case.

Conversely, give the chosen basis an inner product in which it is orthonormal. The two tests make all pairwise inner products of distinct incident vectors nonpositive. Any linear functional positive on a subset is still positive in this description. Apply the half-space lemma below. This also proves a geometric characterization. Each site can have its *own* positive definite metric in which all its bond angles are at least 90°. No consistency between these auxiliary metrics is needed. The physical lengths are still Euclidean. In particular, a shear can change the angles without changing any of statements 1–3.

A site of rank $r$ has at most $2r$ incident edges under this test. Each additional column uses at least one of the $r$ rows. At maximum size the directions consist of $r$ opposite pairs. A failing test supplies a dependent subset of at most four directions and a separating functional.

[The executable test](../../../../tools/ring_star_audit.py) uses rational arithmetic. It returns either a local counterexample or a direction, an order and reconstruction rows. A counterexample uses positive readings. Negate its direction to put those neighbors below the center. A failed drawing can still have some regular orders. The finite basis test is proved here on paper. Lean works directly with the half-space predicate.

~~~sh
python3 -B tools/ring_star_audit.py --demo cube
python3 -B tools/ring_star_audit.py --demo sheared
python3 -B tools/ring_star_audit.py --demo shared
~~~

The cube is a ring system with six square faces. The sheared example has six bonds at one center and includes acute angles. The third example fails through a shared coefficient. To supply a drawing, give the tool a JSON file containing `sites` as distinct triples of integers or rational strings and `edges` as pairs of zero-based indices. For a passing drawing the search tries heights $(1,t,t^2)$ at successive nonnegative integers. Each pair of distinct sites excludes at most two values, so $n(n-1)+1$ trials suffice.

## Why 90° is enough

The qualitative half-space lemma occurs in [J.-P. Serre, *Complex Semisimple Lie Algebras*, Chapter V, section 8, Lemma 4](https://prclare.people.wm.edu/m410f23/Serre_Complex_semisimple_Lie_algebras.pdf#page=38). Its original setting is a proof about bases of root systems. We use the elementary vector statement. For pairwise nonpositive inner products and arbitrary real $a_j$, expanding both squares gives
\[
  \left\|\sum_j |a_j|v_j\right\|\le\left\|\sum_j a_jv_j\right\|.
\]
Hence
\[
  \sum_j |a_j|\langle d,v_j\rangle\le\|d\|\left\|\sum_j a_jv_j\right\|.
\]
If $d$ is positive on each vector, vanishing of the sum on the right forces all coefficients to vanish. For a unit direction with readings at least $\eta>0$ this also gives a conditioning estimate of $\eta\sum_j |a_j|$. [Lean proof](../../../../TetraStereo/Combinatorics/UniversalPackingHemisphere.lean)

For just **one** chosen direction a weaker sufficient test is available. For each pair of earlier bonds $u,v$ require
\[
 \|d\|^2\langle u,v\rangle < \langle d,u\rangle\langle d,v\rangle .
\]
This is strict obtuseness of the transverse projections. For example the three permutations of $(2,1,1)$ have actual pairwise cosine $5/6$ and projected cosine $-1/2$ along $(1,1,1)$. [Vector proof and family](../../../../TetraStereo/Combinatorics/UniversalPackingAzimuth.lean) · [Descent for a common direction](../../../../TetraStereo/Combinatorics/UniversalPackingDescent.lean)

## A sharp angular boundary for the force guarantee

No uniform lower angle smaller than 90° suffices even on graphs of degree three. For $n\ge5$, take two concentric regular $n$-gons with radii $R=1/(2\sin(\pi/n))$ and $R+1$. Connect corresponding vertices by spokes. The lengths are $1$ and $1+2\sin(\pi/n)$, and every two sites are at least one apart. The smallest angle is $\pi/2-\pi/n$.

Write $u_i$ for a radial unit vector and $\theta=2\pi/n$. The sum of the two inward rim displacements on the inner polygon is $-2R(1-\cos\theta)u_i$. Put coefficient $1$ on the inner edges, $-R/(R+1)$ on the outer edges and $2R(1-\cos\theta)$ on the spokes. The outer rim contribution reverses the inner one, and the spoke cancels each. This is a nonzero self-stress. The minimum angle tends to 90° and all lengths tend to one.

**Rational variant.** Fix any positive slack in these limiting angle and length targets. Choose $n$ large enough to leave strict room, increase $R$ slightly, then approximate $R$ and the unit directions rationally, retaining the radial gap one. For consecutive angular gaps $\theta_i$, put $1/\sin\theta_i$ on the corresponding inner edge and multiply this by $-R/(R+1)$ on the outer edge. The tangential components cancel at each vertex. A spoke coefficient $R(\tan(\theta_{i-1}/2)+\tan(\theta_i/2))$ balances the radial components. Distinct directions and strict inequalities persist for sufficiently small perturbations.

Even unit edges are possible if straight subdivisions are allowed. Choose each unit direction as the complex square of a rational unit vector. These directions are dense by the rational circle parametrization and continuity of squaring. Chords between squares of unit vectors $a,b$ have length $2|\det(a,b)|$. All lengths are then rational. Dilate by a common multiple of their denominators large enough that disjoint original edges are at least one apart. Subdivide into unit segments. Points on two incident arms at positive integer offsets $a,b$ are separated in squared distance by at least $(a-b)^2+ab$ since the angles exceed 60°. On each subdivided edge multiply the old stress coefficient by the number of unit pieces. The original forces rescale uniformly and intermediate sites balance. These sharpness arguments are on paper. They say nothing about the occurrence of these geometries in stable molecules.

## Theorem 2. How much arithmetic does one drawing need?

Suppose the squared bond lengths are rational. Let $p$ be an injective solution with **one** regular order. In every open neighborhood of $p$ there is another solution (possibly $p$ itself) obtained from rational trial positions by one sweep through that order. All coordinates of this solution belong to **one common tower** of at most $\max(0,n-1)$ quadratic extensions of the rationals. In particular their common field has dimension at most $2^{\max(0,n-1)}$ over $\mathbb Q$.

The first theorem supplies such an order for every generic direction if the local test passes. In particular, a drawing with no acute bond angles qualifies. The conclusion is an existence result for a short description of a solution. It gives no bound on the number of bits in the starting rationals.

[Order theorem and strictly obtuse equivalence](../../../../TetraStereo/Combinatorics/UniversalPackingNonacute.lean) · [Height theorem](../../../../TetraStereo/Combinatorics/UniversalPackingHeight.lean) · [Contact theorem](../../../../TetraStereo/Combinatorics/UniversalPackingContacts.lean)

**Construction.** The list in the code runs from highest to lowest. Reconstruct it in reverse. Keep a trial point if it has no earlier neighbors. Otherwise correct it against the one, two or three neighbors already placed.

* For one anchor $a$ and squared radius $r$, send $x$ to $a+\sqrt{r/\|x-a\|^2}(x-a)$.
* For two anchors, subtract the two squared distance equations. This locates the center of the intersection circle on the anchor line. Project the displacement of the trial point from the center perpendicular to the line. Normalize that projection to the required radius.
* For three anchors, the two differences determine a foot in the anchor plane by a two-by-two linear system. Keep the component perpendicular to the plane and rescale it to the required height. The trial point chooses the side.

Independence at the target makes the required anchor systems nonsingular and the radial components nonzero. Each operation fixes the target and is continuous near it, also as the earlier anchors vary. Each edge is settled when its later endpoint is written. There is no later change to either endpoint. The finite composition therefore sends all sufficiently close trial points to exact solutions in the requested neighborhood. Shrink the neighborhood to preserve distinct sites and choose a rational trial point by density. A proposed trial still needs checking. Degenerate or distant input can fail.

Each correction uses field operations and at most one new square root shared by all three coordinates. At least the first site is free for a nonempty graph. Adjoining an element $u$ with $u^2$ in the current field costs at most a factor two in dimension, since $1,u$ span the enlarged field. Iteration gives the bound. ∎

[Correction formulas](../../../../TetraStereo/Combinatorics/UniversalPackingRepair.lean) · [Three anchors](../../../../TetraStereo/Combinatorics/UniversalPackingTrilateration.lean) · [Reconstruction](../../../../TetraStereo/Combinatorics/UniversalPackingReconstruct.lean) · [Field](../../../../TetraStereo/Combinatorics/UniversalPackingField.lean) · [Span](../../../../TetraStereo/Combinatorics/UniversalPackingSpan.lean) · [Tower](../../../../TetraStereo/Combinatorics/UniversalPackingTower.lean)

**What survives?** Any joint open condition at the target can be retained. Examples include a finite set of strict handedness signs, disjoint compact nonincident segments and strict distance inequalities. For finitely many rational squared-distance thresholds one can preserve the entire list of less-than, equal-to and greater-than readings if every equality between distinct sites is included as an edge and the augmented graph has a regular order. This last requirement matters. A right angle can turn acute under the reconstruction unless its equality is separately enforced. Strictly obtuse angles persist by openness.

This connects to molecular distance geometry. Earlier anchors and sphere intersections are central to [Lavor, Liberti and Maculan on discretizable molecular distance geometry](https://arxiv.org/abs/q-bio/0608012) and [branch-and-prune methods](https://www.lix.polytechnique.fr/~liberti/bpitor.pdf). Here the zero-, one- and two-anchor steps can leave continuous choices. The rational trials parameterize a dense family of exact witnesses near a regular solution without enumerating a discrete set of conformers.

## What the runtime counts

With an order list of length $n$, reference list of length $m$ and $b$ candidate rows (counted even on rejection), [the eager order check and emitter](../../../../TetraStereo/Combinatorics/UniversalPackingChecked.lean) take exactly
\[
 3n^2+5n+4+\ell(m,\ell(n,1))+b,\qquad \ell(n,k)=1+n(k+1)
\]
steps in the declared cost model. It checks no repeats, coverage of the reference list and at most three earlier neighbors per site. On acceptance with a full reference list, its rows encode precisely the graph distances. Geometric regularity is a separate hypothesis. Rejecting a proposed order does not decide existence.

[The reconstruction sweep](../../../../TetraStereo/Combinatorics/UniversalPackingProgram.lean) takes $1+3b$ steps on the separate ideal real machine with random access and a fixed-size correction counted as one operation. Neither count charges for discovering the drawing, finding rational trials, exact algebraic bit operations or hardware execution. The Python checker additionally performs basis tests and height search. Very large rationals may exceed interpreter conversion limits. An input or serialization error yields no certificate.

## Scope

Theorems 1 and 2 have Lean proofs. The finite basis reduction, extremal polygon examples and their subdivisions above are written arguments. The executable rational checker has independent tests. This division is important for chemistry. Even a perfect geometrical witness needs a separate justification for the lengths, excluded volumes, stereochemical readings and energy model used to interpret it. No claim of historical priority is made.
