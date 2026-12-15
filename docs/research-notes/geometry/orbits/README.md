# When does a ring admit a continuous sign of handedness?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-orbits.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalOrbitResults.lean)

One five-site ring has two chiral path components, yet an exact one-way closure test requires a continuum of distinct messages. The lower bound concerns the specified continuous family and exact communication between two observers.

**Companion notes**

- [How much of a ring must the other arm remember?](continuation-rank.md)

TetraStereo research note · 15 December 2026

[Lean results](../../../../TetraStereo/Combinatorics/UniversalOrbitResults.lean) · [Continuation and cut rank](continuation-rank.md) · [Reproduction package](replay.md)

Keep the five bond lengths, three prescribed right angles and initial pose of a five-site ring fixed. Change only which atoms the observer can distinguish. In one experiment the ring can move to its mirror while staying chiral. In the other **every** such motion passes through one particular achiral shape, up to the allowed exchanges and proper rigid motions. The same rule that identifies two sites changes the topology relevant to a handedness measurement.

This note describes an exact calculation in a three-dimensional constraint model. Chirality is defined relative to a specified marking. Motion means a continuous path through admissible labelled coordinates, with any permitted exchange at the endpoint comparison. No frequency, activation barrier or equilibrium population is assigned.

## One ring, two answers

Let $O,P,T,U,Q$ be the vertices in cycle order. The five edges have unit length. Prescribe right angles at $P,O,Q$. A proper rigid motion [puts every realization in the frame](../../../../TetraStereo/Combinatorics/UniversalOrbitHingeFrame.lean)
\[
 O=0,\quad P=(1,0,0),\quad Q=(0,1,0),\quad T=(1,y,z),\quad U=(x,1,w).
\]
Two poses in this frame with the same labelled proper shape have the same four parameters. The constraints reduce to
\[
 x^2+w^2=y^2+z^2=1,\qquad
 \|T-U\|^2=4-2(x+y+zw)=1 .
\]
Here $x,y>0$. For example if $x\le0$ then $y+zw\ge3/2$, impossible since $(y+zw)^2\le1+w^2\le2$. Vanishing of both $z,w$ would force $x=y=1$ and a closing distance of zero. Every pose is therefore spatial. All distinct vertices are at least one unit apart, adjacent segments meet only at their shared endpoint, and [nonincident edges stay at squared distance at least one half](../../../../TetraStereo/Combinatorics/UniversalOrbitHingeClearance.lean).

For a variable squared closing length $k$ introduce $u=w/(1+x)$ and $v=z/(1+y)$. When $0<k<4$ the denominators are positive. A missing chart point with $x=-1$ or $y=-1$ would already give squared distance at least four. On a ray $(u,v)=r(s,t)$ the equation becomes
\[
 A r^4+B r^2=k,\quad A=(8-k)s^2t^2,\quad
 B=(4-k)(s^2+t^2)-8st .
\]
There is exactly one positive scale on each ray. If $A=0$, then $B>0$. Otherwise the quadratic in $r^2$ has roots of opposite signs. The positive scale varies continuously, including on the axes. The normalized level is a [circle with reflection acting antipodally](../../../../TetraStereo/Combinatorics/UniversalOrbitPuckerCircle.lean). The transformation $(x,w,y,z)\mapsto(-x,-w,-y,z)$ sends $k$ to $8-k$, giving the corresponding description for $4<k<8$. This statement concerns normalized equations. We make no regular-level claim at $k=4$.

At unit length, give every site a distinct label. No pose admits an orientation-reversing symmetry that fixes all labels. The circle and proper alignment give [a path from each pose to its mirror](../../../../TetraStereo/Combinatorics/UniversalOrbitPuckerMotion.lean) without loss of chirality. Five is minimal for this phenomenon with fixed labels. With at most three sites the pose lies in a plane, and with four sites the sign change of the single signed volume forces a planar intermediate pose. The [minimum proof](../../../../TetraStereo/Combinatorics/UniversalOrbitHingeMinimum.lean) does not require a ring.

Now color the vertices $0,1,2,2,1$ in cycle order and preserve all bonds. The only additional permutation is simultaneous reversal $P\leftrightarrow Q$, $T\leftrightarrow U$. Define
\[
 \Delta=\det(P-O,Q-O,T-O)-\det(P-O,Q-O,U-O)=z-w .
\]
Reversal changes the sign of the reference area and exchanges both terms, leaving $\Delta$ unchanged. A mirror negates it. Thus achirality requires $\Delta=0$. Conversely, equality of the heights forces $x=y$ by positivity, and a proper rotation carries the pose to its reversed mirror. The two normalized solutions have
\[
 x=y=1-1/\sqrt 2,\qquad z=w=\pm\sqrt{1-x^2}.
\]
They give [one marked achiral class](../../../../TetraStereo/Combinatorics/UniversalOrbitPuckerCount.lean). The same sample $(x,y,z,w)=(1,1/2,\sqrt3/2,0)$ used in the fixed-label experiment remains chiral, but can now reach a mirror only by passing through this class. The sign of $\Delta$ labels [exactly two chiral path components](../../../../TetraStereo/Combinatorics/UniversalOrbitPuckerComponents.lean) in the full coordinate space. In the half-angle chart these signs correspond to the two open half planes cut by $v=u$, with radial normalization giving the two arcs. Proper alignment supplies the rest of the path in space.

## An exact criterion on arbitrary allowed domains

A marking consists of site colors and a color for every ordered pair, including absence of a bond. Simultaneous permutations must preserve both tables. A proper match allows translation, rotation and an allowed permutation. A mirror match applies inversion as well. The allowed domain $D$ can include asymmetric measurements that break these symmetries.

On the chiral locus $C$ of $D$, seek a continuous real function, nonzero everywhere on $C$, that agrees on proper matches and negates on mirror matches. Form the following signed graph.

* Its vertices are the path components of $C$.
* A positive edge means that some poses in the two components match properly. A negative edge means that some poses match after inversion. Both edges can occur, and loops are allowed.
* The two witnesses for entering and leaving one component may differ. A test using only a single representative could miss an edge.

**For a locally path-connected chiral locus, a single sign exists exactly when every closed walk has an even number of negative edges.** Necessity follows because the sign cannot change along a path. Conversely transport a choice of sign along graph edges. Even parity around every closed walk makes the result independent of route. Components are open in $C$ under the local path-connectedness hypothesis, so the resulting function with values $\pm1$ is continuous. See the [general equivalence](../../../../TetraStereo/Combinatorics/UniversalOrbitGeometrySignWalk.lean) and [formula-producing algorithm](../../../../TetraStereo/Combinatorics/UniversalOrbitGeometrySignCost.lean). On the rational polynomial domains used here the needed topology follows from the earlier decomposition results.

This is signed-graph balance in the sense of [Harary](https://doi.org/10.1307/mmj/1028989917). The geometric step constructs the graph using existential matches over whole components. If the domain is closed under proper marked matches and inversion, the obstruction reduces to a path to a mirror through chiral poses. For asymmetric domains the full walk test can be necessary.

For example retain fixed labels in the five-site model. Let $z,w$ denote the two signed volumes in the displayed frame, evaluated by determinants in any lab frame. Restrict $w\ge0$ and allow either $O_x=0,\ z\ge0$ or $O_x=1,\ z\le0$. A path cannot change $O_x$, and mirror endpoints on the same piece would force both heights to vanish. Nevertheless follow the normalized directions $(0,1)$ to $(1,0)$ on the first piece. Translate to the corresponding point of the other piece, a proper match. Continue to $(0,-1)$, a mirror match to the start. This [odd walk](../../../../TetraStereo/Combinatorics/UniversalOrbitPuckerWalk.lean) forbids a globally consistent sign. The lab restriction is a deliberately asymmetric observation model.

The connection between continuous chirality measures and chiral zeros has a long history. See [Harris, Kamien and Lubensky](https://repository.upenn.edu/server/api/core/bitstreams/1a4566d3-7c55-486a-8b42-e66bc8234ce4/content#page=8), the [calculated enantiomerization example of Mauksch and Schleyer](https://doi.org/10.1002/anie.199718561), and [Wang's two-component treatment of unlabelled tetrahedra](https://arxiv.org/abs/2103.12949). The results here specify a marking, a feasible domain and an exact path or comparison rule. We have not established historical priority.

## A four-site threshold

Allow a single exchange $0\leftrightarrow2$ in the cycle $0,1,2,3,0$. Give each of $01,21,03,23$ its own length window $[1-e,1+e]$ with $e\ge0$. Require distinct vertices. For $i=1,3$ write
\[
 D_i=\|p_0-p_i\|^2-\|p_2-p_i\|^2,\qquad
 V=\det(p_0-p_1,p_2-p_1,p_3-p_1).
\]
A planar placement is achiral. A spatial placement is achiral exactly when $D_1=D_3=0$, since then the exchange preserves every distance and reverses orientation. The two products $VD_1,VD_3$ are individually exchange-invariant and odd under reflection. Their joint zero set is exactly the achiral set.

| Edges with positive width | Minimum number of continuous signed coordinates with no common chiral zero | Chiral path to some mirror |
|---|---:|---|
| 0 | 0 | No chiral pose |
| 1 or 2 | 1 | Impossible |
| 3 or 4 | 2 | Exists arbitrarily near the regular tetrahedron |

For necessity, a chiral path preserves the sign of $V$. Its mirror comparison must use the exchange. Each defect then negates, so both must vanish somewhere, yet never simultaneously. Both pairs need some freedom. At least one nonzero endpoint defect must allow the two lengths to appear in both orders, requiring both edges of that pair to vary. With just one active pair, its product $VD_i$ suffices. With at most one free edge per pair, an exchanged endpoint match between feasible chiral poses is impossible. The signed volume itself works on that domain.

For sufficiency, use squared-length deviations $(s,-s,t,0)$ in the appropriate order. Take $(s,t)=(r(1-2h),rh(1-h))$ for $0\le h\le1$. The pair avoids zero and exchanges at the endpoints. Fix sites 1 and 3 at unit distance on the vertical axis. For deviations $a,c$ of one remaining site from its two unit squared lengths, its height is $(1+a-c)/2$. Fix one horizontal coordinate to $1/\sqrt2$ and take the other as the signed square root of $1/2+a-\mathrm{height}^2$, using opposite signs at sites 0 and 2. The radicands are positive at the regular tetrahedron. All extra open conditions holding there survive for small enough $r$. The [local lift](../../../../TetraStereo/Combinatorics/UniversalOrbitHingeFourLift.lean), [sharp threshold](../../../../TetraStereo/Combinatorics/UniversalOrbitHingeFourThreshold.lean) and [channel count](../../../../TetraStereo/Combinatorics/UniversalOrbitHingeFourPair.lean) are checked. An [executable test](../../../../TetraStereo/Combinatorics/UniversalOrbitHingeFourCheck.lean) checks all sixteen masks at widths 1 and $10^{-100}$. The test takes 16 operations in the declared model, or 8 assuming valid widths. No inference about the strain or chemistry of a real four-membered ring follows from the length-only model.

## A polynomial vector that works without a permanent frame

For any fixed marking, use a covering list of $n$ sites and enumerate the $p$ distinct allowed automorphisms. For each relabelling form a row of $d=n^2+n^3$ entries, using all ordered squared distances and all oriented triple volumes relative to the first listed site. These classify labelled poses up to proper motion, including lower-dimensional poses. Empty inputs have a trivial shape. Encode a row $r_\pi$ by $D_\pi(t)=\sum_j r_{\pi,j}t^j$ and form
\[
 B(s,t)=\prod_{\pi}(s-D_\pi(t)).
\]
Keep repeated geometric rows. The coefficient of $s^p$ is one. The coefficient of $s^i$ has degree at most $(p-i)(d-1)_+$ in $t$. Descend through $i$, subtracting already determined higher powers. At each needed $t$ the values at $s=0,\ldots,i$ suffice. Hence it is enough to sample $s=0,\ldots,p-1$ and $t=0,\ldots,(p-s)(d-1)_+$, a total of
\[
 p+(d-1)_+p(p+1)/2
\]
evaluations. Equality of products recovers precisely the multiset of rows by factoring out common roots. In particular the identity row must match a row of the other pose. The [classifier](../../../../TetraStereo/Combinatorics/UniversalOrbitFingerprintCompact.lean) separates marked proper shapes. Subtract its value on the inverted coordinates to obtain a vector of continuous signed polynomials whose simultaneous zeros are exactly the achiral poses. This latter vector sends all achiral poses to zero, so classification uses the original samples.

### A shorter row, proved here and tested separately

Here is an ordinary mathematical reduction for $n\ge2$. It is outside the Lean classifier above. Put $m=n-2$, let $v_j=p_{j+1}-p_0$ and let $P(t)=\sum_{j=0}^m v_jt^j$. Use
\[
 K_r(t)=P(t)\cdot P(2^rt),\quad r=1,3,5,\qquad
 W(t)=\det(P(t),P(2t),P(4t)).
\]
Sampling each $K_r$ at integers 0 through $2m$ and $W$ at 0 through $3m$ uses $9m+4$ readings. Interpolation gives all four polynomials.

To see why the kernels recover the Gram matrix, subtract the two candidate Gram matrices to obtain a symmetric matrix $A$ of rank at most six. If it is nonzero, choose the first nonzero antidiagonal $i+j=k$. It has at most six nonzero entries. Indeed, take their rows in increasing order and their matching columns in decreasing order. The resulting square minor is triangular with nonzero diagonal since all earlier antidiagonals vanish. Equality of the kernels gives $\sum_j A_{k-j,j}2^{rj}=0$ for $r=1,3,5$ and by symmetry also $r=-1,-3,-5$. These are six consecutive moment equations at distinct nodes $4^j$, with weights $2^{-5j}A_{k-j,j}$. Vandermonde invertibility contradicts nonzero weights.

If the vectors span three dimensions, greedily choose the first three independent indices. Every independent triple in increasing order is componentwise at least this early triple, by prefix rank. Thus the greedy triple is the unique one of minimum index sum. Its contribution to the lowest nonzero term of $W$ is its determinant times a nonzero Vandermonde factor on the three powers of two. The Gram isometry therefore has the correct orientation if $W$ agrees. In lower dimension its restriction can always be extended to a proper motion.

Related techniques appear in [Forbes and Shpilka on low-rank recovery](https://arxiv.org/abs/1111.0663), [Forbes and Guruswami on folded Wronskians](https://eccc.weizmann.ac.il/report/2014/162/) and [Dym and Gortler on separating invariants](https://doi.org/10.1007/s10208-024-09641-2). No optimality of this joint row is asserted. The [integer replay](../../../../tools/ring_polynomial_audit.py) compares the shorter construction with direct congruence checks on six controls and 72 seeded pairs, of which 52 match. Its three examples omitting a kernel show an ambiguity for Gram recovery from the remaining kernels alone. The orientation rows differ on those examples too. Small color classes matter because all permutations within classes are tested before filtering by the bond table.

## How many signed coordinates are needed locally?

For $n\ge4$ fixed labels with three permanently noncollinear anchors, $n-3$ signed volumes suffice. Near a planar embedding with independent rows of the planar squared-length Jacobian this bound is sharp if other constraints are open there. Set anchor heights to zero. For the remaining heights $h$, solve the planar squared-length equations with right side decreased by $(h_i-h_j)^2$ on each edge. Choose an invertible horizontal minor and hold the other horizontal coordinates fixed. The implicit function theorem gives a unique nearby solution even in $h$. Each nonzero height vector gives a chiral pose, and $-h$ gives its mirror. On a small sphere $S^{n-4}$ a continuous odd map to $\mathbb R^{n-4}$ has a zero by [Borsuk–Ulam](https://www.maths.tcd.ie/~dwilkins/Courses/MAU34201/MAU34201_Mich2020_Disquisitions/DisquisitionOnBorsukUlam.pdf). This rules out fewer than $n-3$ signed coordinates. A convex regular planar cycle has independent length rows because a stress would balance two independent incident directions at each vertex, forcing every coefficient to vanish.

[Lean checks the upper bound and the lower-bound reduction](../../../../TetraStereo/Combinatorics/UniversalOrbitAnchorLower.lean). The antipodal theorem and existence of the admissible family are explicit hypotheses there. The Jacobian argument just given is a written proof. Exact angle constraints can remove the required height motions.

Even a five-cycle with all five labels distinct can need three coordinates when permanent anchors are lost. This additional written example uses **vertex injectivity only** and permits crossings. Take four consecutive lengths one and closing length $31/8<L<4$. Put $u_0=u_4=0$ and $u_i=e_i$ for $1\le i\le3$. For a unit vector $v$ set $c_i=\|v\times(u_i-u_{i-1})\|^2$. Each $c_i\le2$ and $c_1+c_4\ge1$. On $[0,1/2]$ the sum $\sum_{i=1}^4\sqrt{1-\lambda^2c_i}$ decreases strictly from 4 to at most $4-1/8$. Hence its unique solution at $L$ is positive, continuous in $v$ by compactness, and even. Use
\[
 p_i(v)=v\sum_{j=1}^i\sqrt{1-\lambda^2c_j}+\lambda\,v\times u_i.
\]
The bond lengths follow by orthogonality. Strictly increasing axial projections separate all vertices. The endpoint vector spans the axis and the three transverse projections span its perpendicular plane. Thus every pose is chiral and $p_i(-v)=-p_i(v)$. Borsuk–Ulam on $S^2$ forces at least three channels. The three triple volumes through the closing chord and pairs of interior sites suffice. This illustrates the importance of the no-crossing assumption in any physical interpretation.

## What is executable and what is counted

The [orbit counter](../../../../TetraStereo/Combinatorics/UniversalOrbitPermCount.lean) accepts a finite rational polynomial formula on coordinates and a marking, with any finite bond graph. If a squared distance changes along a path, it sweeps an interval. Each marked class supplies only a finite set of such readings, so continuum many classes occur. Otherwise a component stays in one labelled proper class, including in degenerate dimension. The algorithm compares algebraic component representatives and retains one record per class. With $k$ representatives the trimming phase needs at most $k(k-1)/2$ pair comparisons.

The [mirror query](../../../../TetraStereo/Combinatorics/UniversalOrbitGeometryClasses.lean) distinguishes five outcomes for a feasible pose. It may be achiral, chiral with absent mirror, chiral with an unreachable feasible mirror, reachable only through an achiral pose, or reachable while chiral. [Population counts](../../../../TetraStereo/Combinatorics/UniversalOrbitPopulations.lean) are images of these sets under proper congruence. In asymmetric domains a class may meet multiple outcomes. Count chiral pairs by restricting first to poses with a feasible distinct mirror, then quotienting by all motions. The [cardinal identity](../../../../TetraStereo/Combinatorics/UniversalOrbitGeometryPairs.lean) adds this count to the all-motion count to recover the proper count. The direct calculation avoids subtracting infinite cardinals.

With $k$ chiral components the sign solver tests $2k^2$ possible signed matches using full endpoint satisfiability. Its graph stage reuses the binary cost algorithm developed for hydrogen exchange. The graph stage alone uses at most $16k^3+12k^2+4k$ comparisons and [exactly $96k^3+78k^2+28k+16$ charged operations](../../../../TetraStereo/Combinatorics/UniversalOrbitGeometrySignCostDecode.lean) in the stated eager arithmetic model. Preprocessing and formula construction have separate recurrences. A [negative certificate](../../../../TetraStereo/Combinatorics/UniversalOrbitGeometrySignCertificate.lean) needs at most $2k$ transitions. The witness theorem provides algebraic comparison endpoints. Trace reconstruction and explicit sampled trajectories are outside the decision cost. Exact arithmetic words, constant-cost label operations and syntax nodes do not predict bit cost or elapsed time.

Run the independent checks with Python 3.10 or later.

```sh
python3 -B tools/ring_orbit_audit.py
python3 -B validation/test_ring_orbit_audit.py
python3 -B tools/ring_polynomial_audit.py
python3 -B validation/test_ring_polynomial_audit.py
```

The [signed-graph audit](../../../../tools/ring_orbit_audit.py) checks sampled endpoints from the three pentagon experiments. The geometric proofs supply the component decomposition. Exhaustive tests cover 4,165 signed graphs with up to three vertices, including self and parallel matches. Of these, 199 admit signs and 3,966 have an odd walk. The independent scripts are outside the kernel proofs.

The method assumes a chemically justified marking and list of admissible constraints. An arbitrary finite ring graph can be represented, including fused or bridged cycles. Whether those constraints faithfully describe a given molecule, its environment, its observation timescale or its nomenclature remains an external question.
