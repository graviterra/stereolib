# The cost of giving every bridge room

[Geometry studies](../) · [Download the ZIP](../../packages/universal-packing.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean)

Extending unit clearance from six junctions to all fifteen sites raises the minimum cosine error for nine bridge bends from about 0.028472 to 0.060286. The all-angle problem has separate bounds. The sharp value here applies to the nine specified bends.

**Companion notes**

- [Where a force must show up](force-and-reconstruction.md)
- [A certified local minimum with one moving bridge](packing/local.md)
- [One bridge forces the sharp angular error](packing/lower.md)
- [A fifteen-site packing at the critical tolerance](packing/upper.md)

**Four coupled rings, fifteen sites and three different tolerances** · TetraStereo research note · 15 December 2026

[Force and reconstruction](force-and-reconstruction.md) · [Lean results](../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean) · [Reproduction package](replay.md)

A common shortcut in distance geometry is to replace a two-bond path with its end-to-end distance. This exactly records the bend for two fixed bond lengths. What happens when we put the middle atoms back and require room for them?

Take two triples $P_0,P_1,P_2$ and $Q_0,Q_1,Q_2$. For each of the nine pairs $P_i,Q_j$ insert a private bridge atom $M_{ij}$ joined by unit bonds to both. This subdivision of $K_{3,3}$ has four independent cycles, eighteen bonds and 87 nonbonded pairs. Write $\delta$ for the largest absolute error $|\cos\theta+1/3|$ among the specified bends. A clearance of one means distances **at least** one, including equality.

| Sites requiring clearance | Bends measured | Best possible error in cosine |
|---|---|---|
| Six junctions | Nine bridges | $(\sqrt{178}-13)/12=0.02847200534\ldots$ |
| All fifteen | Nine bridges | $\frac14\sqrt{(4751-13\sqrt{133033})/162}=0.0602861325358126\ldots$ |
| All fifteen | Nine bridges and eighteen junction bends | Between $0.15319008993$ and $0.29826385222$ |

The [six-junction result, prior ZIP](../../packages/universal-hinges.zip) is the starting point. The second row is sharp by a written proof with integer interval checks. In the third row Lean proves a necessary bound and an independent local existence proof supplies the upper bound. **The global optimum for all 27 bends remains open.** The model uses idealized centers, unit bonds and a uniform distance threshold. Its numbers are dimensionless.

## One crowded bridge sets the exact limit

Call the value in row two $\delta_*$, and put $w=4\delta_*$, $L=8/3-w/2$ and $U=8/3+w/2$. The bridge cosine is $1-\|P_i-Q_j\|^2/2$. At the optimum the squared cross distances are forced, up to relabeling, to be
\[
 \begin{pmatrix} U & L & L\\ L & U & U\\ L & U & U\end{pmatrix}.
\]

* [Lower bound](packing/lower.md). The planes of the two triangles have a common direction. In projection along a distinguished pair, the four outer rays must alternate. The central bridge must fit on a circle outside the forbidden arcs cut out by these rays. Two necessary inequalities leave one point in five variables. The [integer check](../../../../tools/ring_packing_lower.py) uses 1,993 leaves and ten derivative signs near that point. This relaxation ignores collisions between bridges entirely.
* [Attainment](packing/upper.md). The surviving six junctions and central bridge are fixed up to isometry. Eight other bridges can be placed simultaneously with slack. The [exact check](../../../../tools/ring_packing_upper.py) counts five nonbonded contacts at one and 82 other squared distances above $1.051$. Every bend is noncollinear.

A useful cancellation explains a number in the construction. Put four unit vectors about the central bridge into two pairs of squared spans $s,t$. If the four squared cross distances alternate in a checkerboard between $2-2\gamma+w/2$ and $2-2\gamma-w/2$, then
\[
 (st-w^2)\left((4-s)(4-t)-16\gamma^2\right)=0.
\]
Each pair sum is perpendicular to both pair differences. In three dimensions at least one of the two Gram determinants vanishes. For $\gamma=-1/3$, $s=1$ and $t>w^2$ this forces $t=92/27$ **independently of the tolerance**. The remaining contacts give $81w^4-4751w^2+276=0$. Its small positive root gives row two. Lean checks the [factorization](../../../../TetraStereo/Combinatorics/UniversalPackingCriticalChecker.lean) and [recovery from the specified contacts](../../../../TetraStereo/Combinatorics/UniversalPackingCriticalContacts.lean). The argument forcing those contacts globally uses the written and interval proofs above.

### Why a good bridge optimum can be a bad chemical target

At equality $M_{00}$ also touches $Q_1$. Thus $M_{00}$ and $M_{01}$ lie on the same circle of points one unit from both $P_0$ and $Q_1$. Its squared diameter is $4-L$. At $P_0$ the cosine between these bonds is therefore at least
\[
 1-(4-L)/2=1/3-\delta_*.
\]
**Every** optimum for the nine bridge bends incurs an error at least $2/3-\delta_*>0.606$ at a junction. This conclusion uses the forced contacts, so choosing different positions for the eight free bridges cannot cure it. Allowing somewhat worse bridge bends can more than halve the worst error over all bends.

## A lower bound when every bend counts

Let $\delta$ now apply to all 27 bends. [Lean proves](../../../../TetraStereo/Combinatorics/UniversalPackingTightCubic.lean)
\[
 108\delta^3-216\delta^2+135\delta-16\ \ge 0,
 \qquad \delta\ge 0.15319008993452060447858945553\ldots .
\]
The exact lower bound is the unique real root of the displayed cubic. The proof needs only the distance floor within each triple and the unit bonds, the two-sided limits on bridge cosines and the **upper** limit on junction cosines. No bridge exclusion radii enter.

Here is the argument. It suffices to take $\delta<1/4$. Reset $c=1/3-\delta$, $L=2+2c$, $U=8/3+2\delta$, $w=U-L=4\delta$ and $T=(1+2c)^2$. The cross spans squared lie in $[L,U]$. Each triangle is noncollinear since otherwise the spread of squared distances to any opposite site would be at least one. Use a common direction of their planes. Projecting perpendicular to it within each plane gives middle vertices $X,Y$. From those vertices to convex averages of the other two there are opposite vectors $A,B$ of lengths $a,b>0$. Indeed $2(Y-X)\cdot A\ge1-w>0$ by expanding the squared distances from the first triangle to $Y$ and averaging. Likewise $2(X-Y)\cdot B\ge1-w>0$, forcing opposite directions. Let $M$ bridge $X,Y$ and $d=\|X-Y\|^2$.

For an outer vertex $X'$ let $N$ bridge it to $Y$ and put $u=\|X'-Y\|^2$. The projection of $X'-M$ on the unit vector $N-Y$ is at least $u/2+c$. Squaring gives $\|X'-M\|^2\ge T+(u-L)$. Compare distances to $M$ first relative to $Y$ and then relative to each opposite outer vertex. Expanding the squares and averaging gives
\[
 \begin{aligned}
 T-1+(d-L)&\le 2(Y-M)\cdot A,\\
 T-1-w&\le 2(Y-M)\cdot A-2ab .
 \end{aligned}
\]
For the second line use $\|X'-M\|^2\ge T$ and bound the difference of the squared cross spans to the same outer vertex by $w$.

Give the second line weight $r\in(0,1]$ and the first weight $1-r$. Combine with the reversed pair of inequalities using respective weights $b/(a+b)$ and $a/(a+b)$ so the position of $M$ cancels. Set $h=2ab/(a+b)$. Since $h^2\le ab$,
\[
 T-1 \le rw-(1-r)(d-L)+h\sqrt d-2rab
       \le rw-(1-r)(d-L)+d/(8r).
\]
At $r=1$ this implies $T\le1+w+U/8$ and hence $\delta>0.139$. Now $r=\sqrt{L/(8w)}$ lies between $1/2$ and $3/4$, so $r(1-r)\ge1/8$. The coefficient of $d$ is nonpositive. Substitution of $d=L$ gives $T-1\le\sqrt{Lw/2}$, which yields the cubic. [First bound](../../../../TetraStereo/Combinatorics/UniversalPackingAngles.lean) · [Weighted bound](../../../../TetraStereo/Combinatorics/UniversalPackingTightDepth.lean)

## The all-angle upper bound has a moving part

[The local certificate](packing/local.md) places a local minimum in
\[
 0.2982638522171379175431\le\delta_{\rm loc}\le0.2982638522171379175883 .
\]
A rational contraction estimate locates an exact solution of the active equations. A separate finite-displacement estimate proves strict growth on a core of fourteen sites after removing rigid motions. The fifteenth site $M_{11}$ can move by at least $0.08$ radians either way on its circle while preserving the value. Thus a full-rank calculation with an extra pin could have hidden an actual conformational freedom. The [replay](../../../../tools/ring_packing_local.py) checks the bounds used in the written proof. Global optimality would require excluding other configurations.

There is a connection to [the reconstruction theorem](force-and-reconstruction.md). Because this tolerance is strictly below $1/3$, every incident bond angle at the solution is strictly obtuse. Every generic height order therefore works for the **bond graph**, including all four independent cycles. The theorem preserves the unit bonds exactly and can preserve strict inequalities. Keeping additional active equalities in that sweep requires a regular order for the graph augmented by those equalities.

## A general way to keep the missing coordinate

Fixing both bond lengths and the bend at a bridge can still leave a circle of positions. Eliminating that atom separately in two local tests would let them choose different positions. There is a way to keep exactly enough information for the tests to agree.

Let $J$ be retained sites and $B$ any sites each having two specified squared distances to distinct retained anchors. Both squared distances are rational constants. There may be additional constraints, including interactions between different members of $B$. For a bridge $x$ with anchors $a,b$, put $d=b-a$. Take $e=(1,0,0)$ if $d_0=0$ and $e=(0,1,0)$ otherwise. Share the single real number
\[
 k(x)=\operatorname{sgn}_{+}\det(x-a,d,e)\,(1+\|x-a-e\|^2)
\]
where zero takes the positive sign. The magnitude records distance to a third, off-axis anchor. The sign distinguishes reflection through the anchor plane. With the original two distances this determines at most one point, including at tangency. The code is piecewise polynomial and need not be continuous. [Lean injectivity proof](../../../../TetraStereo/Combinatorics/UniversalPackingCode.lean)

For each local constraint, quantify temporary Cartesian copies of its bridge sites and impose the shared numbers and arm lengths. Check that every bridge number is realizable, including those never observed. Require distinct sites. The local witnesses agree wherever they overlap by uniqueness. Conversely one full drawing supplies all the local witnesses. Thus for fixed shared data the joint test is equivalent to one unique common placement. There is **no restriction on the intersection pattern** of the tests. The conclusion depends on what is shared. Individual yes/no answers discard the information that makes the proof work.

[Local elimination](../../../../TetraStereo/Combinatorics/UniversalPackingLocal.lean) · [Common drawing](../../../../TetraStereo/Combinatorics/UniversalPackingGlue.lean) · [Metered decision](../../../../TetraStereo/Combinatorics/UniversalPackingRuntime.lean)

The seven constraint types cover bond and nonbonded distances, dot products, bends, handedness, a specified alkene reading and disjoint segments. Each [local query](../../../../TetraStereo/Combinatorics/UniversalPackingQuery.lean) names at most four sites and uses at most twelve temporary Cartesian variables, plus access to the shared anchor data. Four bridges can refer to eight further anchors. Global projection uses $3|J|+|B|$ real variables with duplicate-free full enumerations. The Lean cost model includes the local projections, global projection and ground rational decision. Fewer global variables need not mean less work. Taking $B$ empty leaves the full Cartesian decision for arbitrary finite graphs in this language.

## When endpoint clearance also protects bonds

For the unit cage the squared distance between any two nonincident straight bonds is at least $1/2$. Indeed, take independent random endpoints of the two bonds with means at the chosen segment points. The expected squared separation is at least one and equals the squared separation of the means plus two variances, each at most $1/4$.

[Lean also gives the sharp general bound](../../../../TetraStereo/Combinatorics/UniversalPackingSegmentOptimal.lean). Normalize radii to $[1,R]$. Require each of the four cross distances to be at least the sum of the corresponding endpoint radii. Let each bond length be at most $\gamma\ge0$ times its own sum of endpoint radii. The greatest uniform lower bound on the squared gap is
\[
 \max\{0,\min(4-2\gamma^2,(1+R)^2-\gamma^2(1+R^2))\}.
\]
This guarantees disjointness exactly when $\gamma^2<(1+R)^2/(1+R^2)$. Outside that range particular drawings may still pass. This statement concerns straight segments and the stated cross distances.

## How to check an actual drawing

The [packing checker](../../../../tools/ring_packing_audit.py) accepts arbitrary lists of two-bond unit paths. It projects rational trial positions onto the exact bridge circles. Distances between bridges can involve two square roots. The checker evaluates the sign of $A+B\sqrt r+C\sqrt s+D\sqrt{rs}$ by sign-aware squaring. A failed certificate leaves the feasibility question open.

The [bridge-only trial](packing/k33.json) passes at $0.060286133$. The [all-angle trial](packing/k33-all-angles.json) passes at $0.298263852219$ with every nonbonded squared distance strictly greater than $1.0000000000005$. These are additional feasible drawings. The exact threshold and the local minimum above have separate proofs.

~~~sh
p=docs/papers/ring-motion-manuscript/packing
python3 -B tools/ring_packing_audit.py "$p/k33.json"
python3 -B tools/ring_packing_audit.py "$p/k33-all-angles.json"
python3 -B tools/ring_packing_lower.py
python3 -B tools/ring_packing_upper.py
python3 -B tools/ring_packing_local.py
~~~

The geometric theorems take the graph and constraints as supplied. Neither the arithmetic cost model nor the geometric certificates establish experimental stability, a universal fit of these parameters to chemistry, automatic CIP priorities, or a bit-complexity bound for the full software stack.
