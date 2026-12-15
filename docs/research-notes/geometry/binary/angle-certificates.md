# Three rational numbers certify a bend under every allowed displacement

[Geometry studies](../) · [Download the ZIP](../../packages/universal-binary.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean)

**Unequal bond lengths and a moving center in three dimensions** · TetraStereo research note · 15 December 2026

[Lean entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryStress.lean) · [β-Cyclodextrin case study](physical-cell.md) · [Reconstruction orders, prior ZIP](../../packages/universal-packing.zip)

Let $u,v\in\mathbb R^3$ be the two rays from a common center to its neighbors. Move the center by $i$ and the neighbors by $j,k$. Each displacement lies in its own closed Euclidean ball of radius $r\ge0$. The center displacement occurs **in both rays**. We ask whether
\[
 F(i,j,k)=(u+j-i)\cdot(v+k-i)<0
\]
for every allowed triple. A right angle or a collapsed arm fails this strict test. There is no constraint on the new bond lengths.

## A test using only the Gram data

Set $X=\|u\|^2$, $Y=\|v\|^2$, $Z=u\cdot v$ and $R=r^2$. Define
\[
\begin{aligned}
 \Delta &=4(a-1)bc-a-b-c,\\
 S &=\Delta(a+b+c)R+b(a+c)X+c(a+b)Y+(4a-2)bcZ .
\end{aligned}
\]

**Theorem.** The bend stays strictly obtuse for every allowed displacement if and only if there are **rational** $a,b,c$ satisfying
\[
 \boxed{a>1,\quad b>0,\quad c>0,\quad \Delta>0,\quad S<0.}
\]
The rational multipliers work for arbitrary real input vectors. When $X,Y,Z,R$ are rational, [`Stress.verify`](../../../../TetraStereo/Combinatorics/UniversalBinaryStressRational.lean) checks a proposed triple using rational arithmetic alone. Rejecting one triple leaves the question open. The theorem gives no size bound for the rational certificate.

**Worked example.** Take $u=(1,0,0)$, $v=(-3,2,0)$ and $r=3/8$. For $(a,b,c)=(5,5,1)$ we obtain $\Delta=69$ and
\[
  S=69\cdot11\cdot9/64+30+130-270=-209/64.
\]
Thus the dot product stays at most $-209/(64\cdot69)$. This example uses unequal lengths. The simpler sufficient condition below fails since $\sqrt8+(3/8)(2+2\sqrt2)>\sqrt{20}$. The numbers illustrate the test in arbitrary units.

## Why three multipliers suffice

### 1. Balance at a maximum

Assume $r>0$. First maximize $F$ on the product of the three **spheres** of radius $r$. Compactness gives a maximizer. Write $U=u+j-i$ and $V=v+k-i$ there. The derivatives in the three displacement variables are $-(U+V),V,U$. With the other two variables fixed, each endpoint maximizes a linear functional on its sphere. For the center, subtracting $\|i\|^2$ leaves a linear functional plus a constant. Consequently
\[
 -(U+V)=2ai,\qquad V=2bj,\qquad U=2ck,
 \qquad a\ge1,\quad b,c\ge0.
\]
Indeed a vector maximizing $g\cdot x$ on the sphere points along $g$ when $g\ne0$, and the multiplier may be zero for $g=0$. Restoring the center square adds one to its multiplier. This proves the signs along with stationarity, including degenerate cases. [Sphere maximum](../../../../TetraStereo/Combinatorics/UniversalBinaryStressSphere.lean) · [Balance](../../../../TetraStereo/Combinatorics/UniversalBinaryStressBalance.lean)

### 2. A common normal tests every direction of a scalar quadratic

Define the penalized function
\[
 P=F+a(R-\|i\|^2)+b(R-\|j\|^2)+c(R-\|k\|^2).
\]
It majorizes $F$ on the three balls and equals $F$ on the three spheres. At balance its linear variation vanishes. The exact change for increments $x,y,z$ is
\[
 (y-x)\cdot(z-x)-a\|x\|^2-b\|y\|^2-c\|z\|^2.
\]
On each Cartesian axis this is $-\tfrac12 t^\mathsf{T}Mt$, where $t$ collects that axis's three increments and
\[
 M=\begin{pmatrix}
 2(a-1)&1&1\\
 1&2b&-1\\
 1&-1&2c
 \end{pmatrix}.
\]

The key step is **necessity** of positive semidefiniteness. Balance gives $ai+bj+ck=0$. Since $a\ge1$, the three displacements span at most a plane. Choose a common normal $n$ with length $r$. For any scalar $s$ and one of the three displacements $w$, put
\[
 w_s(t)=w+\frac{2st}{1+(st)^2}(n-stw).
\]
This curve has constant norm $r$ and derivative $2sn$ at zero. Use three independent choices $s_1,s_2,s_3$ with the same $n$ and $t$. Along these curves $P$ cannot increase. Divide its quadratic change by $4t^2$ and let $t$ tend to zero. With $s=(s_1,s_2,s_3)$ the limit is $-\tfrac12 r^2s^\mathsf{T}Ms\le0$. Thus $M$ is positive semidefinite. The [exact variation](../../../../TetraStereo/Combinatorics/UniversalBinaryStressIdentity.lean) and [sphere-curve limit](../../../../TetraStereo/Combinatorics/UniversalBinaryStressTurn.lean) avoid any assumption that the maximum is isolated.

Conversely, a positive semidefinite $M$ makes the change in $P$ nonpositive for **all** increments. Thus the sphere maximum also maximizes $P$ on unrestricted space and $F$ on the three balls. This establishes a global bound from the local calculation. [Maximum theorem](../../../../TetraStereo/Combinatorics/UniversalBinaryStressCeiling.lean)

### 3. The determinant and the value

Under the multiplier signs above, $M$ is positive semidefinite exactly when $\Delta\ge0$. Necessity follows from $\det M=2\Delta$. For sufficiency observe that
\[
 c\big(4(a-1)b-1\big)=\Delta+a+b>0.
\]
The first two leading minors are therefore positive. Eliminating these two positive pivots leaves a final pivot with the sign of the determinant, including zero. [Lean proof by completing squares](../../../../TetraStereo/Combinatorics/UniversalBinaryStressCubic.lean)

When $\Delta>0$, the unrestricted stationary equations for $P$ are
\[
 M(i,j,k)^\mathsf{T}=(-u-v,v,u)^\mathsf{T}
\]
on each axis. Solving gives
\[
\begin{aligned}
 \Delta i&=-b(2c+1)u-c(2b+1)v,\\
 \Delta j&=(a+c)u+c(2a-1)v,\\
 \Delta k&=b(2a-1)u+(a+b)v.
\end{aligned}
\]
At this stationary point $2P=2(a+b+c)R+u\cdot V+v\cdot U$. Substituting gives $\Delta\max P=S$. Hence a passing triple bounds every allowed $F$ by $S/\Delta<0$. The stationary point of this auxiliary problem need not lie inside the balls. [Elimination proof](../../../../TetraStereo/Combinatorics/UniversalBinaryStressScore.lean)

### 4. Singular maxima and rational certificates

Suppose the actual maximum is $m<0$. The sphere calculation gives a global majorant $P\le m$, potentially with $\Delta=0$. But
\[
 (a-1)(4bc-1)=\Delta+1+b+c>0.
\]
In particular $4bc>1$ and $b,c>0$. Increase $a$ by $\varepsilon=-m/(2R)>0$. The determinant factor increases by $\varepsilon(4bc-1)>0$, while the new majorant is everywhere at most $m+\varepsilon R=m/2<0$. The preceding elimination now applies. At $r=0$, initial strict negativity persists at some positive radius by continuity. The same passing triple also works at zero because $S$ increases with $R$. [Strict certificate theorem](../../../../TetraStereo/Combinatorics/UniversalBinaryStressDual.lean)

All five final inequalities are strict and polynomial in the multipliers. Their solution set is open. Any nonempty such set meets $\mathbb Q^3$, proving the rational form. This step need not preserve the maximizing triple, only its strictly negative bound. [Rationalization and checker](../../../../TetraStereo/Combinatorics/UniversalBinaryStressRational.lean)

## Equal lengths and overlapping rings

A quick condition for any arms is
\[
 \|u+v\|+(2+2\sqrt2)r<\|u-v\|.
\]
The center contributes at most $2r$ to the change of the sum vector. The parallelogram identity gives $\|j+k\|+\|j-k\|\le2\sqrt2\,r$. These bounds imply $\|U+V\|<\|U-V\|$.

For equal lengths the condition is also necessary. If initially obtuse, choose perpendicular unit vectors $q,t$ along $u+v,u-v$, taking any perpendicular $q$ when the sum vanishes. At the radius of equality take $i=-rq$, $j=r(q-t)/\sqrt2$, $k=r(q+t)/\sqrt2$. This makes $\|U+V\|=\|U-V\|$, so strict obtuseness fails there and at any larger allowed radius. An initially nonobtuse pair already fails at zero. [Quick test](../../../../TetraStereo/Combinatorics/UniversalBinaryStabilityGap.lean) · [Equal-arm proof](../../../../TetraStereo/Combinatorics/UniversalBinaryStabilitySharp.lean)

For a fixed finite graph, one passing triple per incident pair controls **all bends simultaneously**. Each local guarantee holds for every displacement of its three sites, including the displacements shared with other bends. Conversely, a local violation extends to the graph by leaving all other sites fixed. Preserving distinct sites as well requires every initial pair distance to exceed $2r$, since equal or smaller distances permit a collision at the midpoint. [Graph theorem](../../../../TetraStereo/Combinatorics/UniversalBinaryStress.lean)

The [physical-cell study](physical-cell.md) separates the first right angle in β-cyclodextrin from the later loss of regularity of a reconstruction order. The criterion here settles the geometric angle question for arbitrary arm lengths. The cell study has its own interval computations and structural assumptions. These results concern independent displacement balls around a supplied drawing. They do not establish probable motion, energy barriers, chemical stability or historical priority.
