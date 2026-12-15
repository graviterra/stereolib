# A certified local minimum with one moving bridge

[Geometry studies](../../) · [Download the ZIP](../../../packages/universal-packing.zip) · [Study](../README.md) · [Replay guide](../replay.md) · [Proof entry point](../../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean)

[All-site packing](../README.md) · [Rational replay](../../../../../tools/ring_packing_local.py) · [Trial coordinates](k33-all-angles.json)

Minimize the largest absolute error from cosine $-1/3$ over **all 27 bends**
of the subdivided $K_{3,3}$. The 18 bonds have unit length, and every
nonbonded distance is at least one. There is a local minimum with

\[
  0.2982638522171379175431 \le \delta_* \le 0.2982638522171379175883 .
\]

Up to rigid motions, fourteen sites are fixed in every nearby placement attaining $\delta_*$.
The remaining bridge can rotate through at least $0.08$ radians in either
direction. This result gives a feasible upper bound for the global problem.
A lower optimum in another neighborhood remains possible. The proof
concerns the specified geometric constraints and makes no energy claim.

## The active equations

Number the junctions $P_0,P_1,P_2,Q_0,Q_1,Q_2$ from 0 to 5 and the
bridges $M_{ij}$ by $6+3i+j$. Write $z_{ij}$ for a squared distance
between numbered sites. With two unit bonds the cosine is $1-z_{ij}/2$.
Introduce $d=2\delta$, $L=8/3-d$ and $U=8/3+d$. For each bend take both
slacks $z_{ij}-L$ and $U-z_{ij}$. Add $z_{ij}-1$ for each of the 87
nonbonded pairs. Feasibility requires all 141 slacks to be nonnegative.

Set the following 21 slacks to zero.

| Family | Active condition |
|---|---|
| Nine private bends | The squared $P_iQ_j$ spans have rows $(U,L,L)$, $(L,U,U)$, $(L,U,U)$. |
| Nine junction bends | $z=L$ on $(6,7),(6,8),(9,11),(12,14),(6,9),(6,12),(7,13),(8,11),(8,14)$. |
| Two junction bends | $z=U$ on $(13,14),(11,14)$. |
| One clearance | $z_{6,11}=1$. |

Together with the 18 bond residuals $z-1$ these form the map $F$.
The signs of the inequality rows matter in the minimum proof.

## Existence by contraction

Divide the archived integer coordinates by their scale and append
$d_0=0.59652770443428$. This is the trial vector $x_0$. The exact feasible
drawing obtained by projecting the archived bridge positions in the
[separate audit](../../../../../tools/ring_packing_audit.py) is a different
placement. Here the raw coordinates only locate a small box.

Fix the three coordinates of site 0, the $y,z$ coordinates of site 1
and the $z$ coordinate of site 2 at their trial values. For existence
only, fix the $x$ coordinate of site 10 as well. This leaves 39 variables
including $d$. Use the closed max-norm box of radius $e=10^{-9}$ around
the remaining trial entries. All matrix norms below are induced infinity
norms, the maximum absolute row sum.

Let $J$ be the Jacobian of $F$ and $M=J(x_0)^{-1}$ computed by rational
elimination. In each squared-distance row at most six derivatives vary,
each by at most $4e$. The $d$ derivative is constant. Hence

\[
 \|I-MJ(x)\|_\infty\le q=24e\|M\|_\infty.
\]

The replay gives $\|M\|_\infty<70.535$, $q<0.000001693$ and
$b=\|MF(x_0)\|_\infty<7.302\cdot10^{-12}$. Since $b+qe<e$,
$x\mapsto x-MF(x)$ maps the box into its interior and is a contraction.
Its unique fixed point $x_*$ solves the active equations and satisfies
$\|x_*-x_0\|_\infty\le b/(1-q)$.

The quadratic remainder in any row under a displacement of max norm $r$
has absolute value at most $3(2r)^2$. Consequently

\[
 \|x_*-(x_0-MF(x_0))\|_\infty
 \le 12\|M\|_\infty\left(\frac{b}{1-q}\right)^2.
\]

Applying this bound to $d$ and dividing by two gives the interval above.
For each omitted slack $g$, the replay bounds its value below throughout
the box by $g(x_0)-e\|\nabla g(x_0)\|_1-12e^2$. The smallest of these
120 bounds exceeds $0.161125$. All bends are noncollinear, since
$0<L<U<4$. The unit spacing excludes intersections of disjoint unit
bonds. Indeed the mean of the four squared cross distances between
endpoints of intersecting segments, weighted by the intersection
parameters, is at most $1/4+1/4$ by the segment variance identity.

## Strict growth on fourteen sites

Drop site 10 and its two unit equations. Keep the $P_1Q_1$ span constraint
because it still specifies the angle at the dropped bridge. No other
active inequality involves that site. The six rigid-motion pins now give
a square map $G$ with 37 variables and 37 rows, of which 16 are bond
equations. Use the projected box. Put $N=DG(x_0)^{-1}$ and
$q_c=24e\|N\|_\infty$. The same bounds $70.535$ and $0.000001693$ apply.
The inverse series for $N DG(x)$ gives

\[
  \|DG(x)^{-1}-N\|_\infty
  \le \frac{q_c}{1-q_c}\|N\|_\infty < 0.000119405.
\]

In the last row of $N$, corresponding to $d$, subtract this loss from
each of the 21 inequality coefficients. Every result exceeds $0.003966$.
This uniform sign certificate permits a finite comparison.

Let $y$ denote the projected root and $x$ any feasible pinned core in
the box. Degree at most two gives the exact identity
\[
 G(x)-G(y)=DG((x+y)/2)(x-y).
\]
The bond entries on the left vanish and all other entries are nonnegative.
Multiplying by the last row of the inverse at the midpoint yields
\[
 d(x)-d(y)\ge0.003966\|G(x)-G(y)\|_\infty.
\]
Since the inverse norm is less than $70.536$, this implies
\[
 \boxed{\delta(x)-\delta_*\ge0.000028\|x-y\|_\infty.}
\]
In particular equality of objectives forces equality of all pinned core
coordinates. Every feasible full placement projects to a feasible core,
with $d$ chosen to be twice its actual maximum cosine error.

## Removing the pins and moving the bridge

Translate site 0 to its fixed value. Let $u,v$ be the displacements of
sites 1 and 2 from it. The differential of the three rotation pins with
respect to an infinitesimal rotation $\omega$ consists of the $y,z$
components of $\omega\times u$ and the $z$ component of $\omega\times v$.
Its determinant is $u_x(u_xv_y-u_yv_x)$. The replay bounds both factors
away from zero throughout the box by allowing every displacement component
an error of $2e$. The implicit function theorem therefore moves every
sufficiently nearby placement continuously to this six-pin slice by a
proper rigid motion. The projected root is interior, so the growth bound
applies after this adjustment. The seventh pin played no role in this
comparison.

With the core fixed, site 10 lies on the circle of points at unit distance
from sites 1 and 4. Their squared span is $U\in(3,4)$, so the radius
$\sqrt{1-U/4}$ is positive and less than $1/2$. Rotating by at most
$0.08$ radians moves the bridge by less than $0.04$. Each affected
nonbonded distance initially exceeds $\sqrt{1.161}>1.04$. Each affected
junction bend spans at most two units both before and after rotation, so
its squared span changes by less than $4\cdot0.04=0.16$. Every such
inequality was inactive. The active spans and contact are unchanged.
This proves that the free rotation persists over a definite arc and
accounts for all nearby placements attaining $\delta_*$ modulo proper rigid motions.

## Reproduction

Run from the repository root with Python 3.10 or newer.

```sh
python3 -B tools/ring_packing_local.py
python3 -B validation/test_ring_packing_local.py
```

The calculation uses standard-library rational arithmetic. The tests
multiply both inverse matrices in both orders, independently check the
slack signs and quadratic secant identity, and exercise rejection of
altered input. This is a mathematical proof with exact computational
checks. No Lean formalization of this certificate is claimed.
