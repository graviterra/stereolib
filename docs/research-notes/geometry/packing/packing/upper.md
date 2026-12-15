# A fifteen-site packing at the critical tolerance

[Geometry studies](../../) · [Download the ZIP](../../../packages/universal-packing.zip) · [Study](../README.md) · [Replay guide](../replay.md) · [Proof entry point](../../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean)

[Back to the packing problem](../README.md) · [Lower bound](lower.md) · [Exact replay](../../../../../tools/ring_packing_upper.py)

Let each of the nine edges of $K_{3,3}$ have a private bridge site and two unit bonds. We construct a drawing in which every two sites are at least one unit apart and the largest absolute bridge cosine error from $-1/3$ is
\[
  \delta_* = \frac14\sqrt{\frac{4751-13\sqrt{133033}}{162}}
  =0.060286132535812616\ldots .
\]
There are exactly five nonbonded pairs at distance one. The construction imposes no preferred angles at the six junctions.

## How the contact equations select a root

Put $w=4\delta_*$, $U=8/3+w/2$, $L=U-w$ and $R=\sqrt U$. The nine squared distances between junctions $P_i$ and $Q_j$ will be
\[
  \begin{pmatrix} U&L&L\\ L&U&U\\ L&U&U \end{pmatrix}.
\]
With two unit bonds the bridge cosine is $1-\|P_i-Q_j\|^2/2$. Thus the displayed distances give the two allowed extreme errors.

Take the $P_0Q_0$ axis vertical, $P_0$ at the origin and $Q_0$ at height $R$. We seek unit contacts from $P_0$ to both other $P$ sites and from $Q_0$ to $Q_2$. Write $t=\|Q_1-Q_0\|^2$. The short cross distances then specify the axial displacements $a$ upward and $k$ downward, with $Q_2$ displaced downward by $a$.

\[
\begin{aligned}
 a&=(1+w)/(2R),& k&=(t+w)/(2R),\\
 Y&=1-a^2,& V&=t-k^2,\\
 B&=w-a^2,& C&=ak-w,\\
 H&=(1-w)/4,& N&=(t-w)/4,& D&=1-U/4.
\end{aligned}
\]

Consider the three horizontal projections of $P_2-P_0$, $Q_1-Q_0$ and $M_{00}-P_0$, where $M_{00}$ is the central bridge. Their squared lengths are $Y,V,D$. The long $P_2Q_1$ span gives horizontal dot product $C$. Unit contacts of $M_{00}$ with $P_2$ and $Q_1$ give the other two dot products $H$ and $N$. All three vectors lie in a plane, so
\[
  0=\det\begin{pmatrix}Y&C&H\\C&V&N\\H&N&D\end{pmatrix}
  =-\frac{(t-w^2)(27t-92)}{24(3w+16)}.
\]
Since $t\ge1>w^2$, this forces $t=92/27$ regardless of the precise tolerance in this contact pattern.

### Why the tolerance drops out

The same cancellation holds for **any target cosine** $\gamma$ when the four sites $P_0,P_2,Q_0,Q_1$ are all unit distance from $M_{00}$ and the four cross spans alternate between $2-2\gamma+w/2$ and $2-2\gamma-w/2$ in squared units. Write $s=\|P_2-P_0\|^2$, retaining $t=\|Q_1-Q_0\|^2$. If $st>w^2$, then
\[
  \boxed{(4-s)(4-t)=16\gamma^2.}
\]

To see this, center at $M_{00}$ and denote the four unit position vectors in that order by $u_0,u_2,v_0,v_1$. Their cross dot products alternate between $\gamma-w/4$ and $\gamma+w/4$. The differences $u_0-u_2$ and $v_0-v_1$ have squared lengths $s,t$ and dot product $-w$. Their Gram determinant is positive, so they span a plane. Both sums $u_0+u_2$ and $v_0+v_1$ are perpendicular to this plane, by equal norms within each pair and equal row and column sums of the cross dot products. Consequently the sums are linearly dependent. Their squared lengths are $4-s$ and $4-t$, and their dot product is $4\gamma$, proving the formula. At $\gamma=-1/3$ and $s=1$ we recover $t=92/27$.

### The tolerance for this construction

We choose opposite directions for the horizontal projections of $Q_1-Q_0$ and $Q_2-Q_0$. Their dot products with the projection of $P_2-P_0$ must be $C$ and $-B$ respectively. The compatibility equation becomes
\[
  0=YC^2-B^2V
   =\frac{65(81w^4-4751w^2+276)}{972(3w+16)^2}
   \qquad(t=92/27).
\]
The small positive root is the value given above. The [lower bound](lower.md) treats arbitrary placements. Here we need only realize this particular contact pattern.

## The six junctions and the central bridge

With $t=92/27$, set
\[
 y=\sqrt Y,\quad v=\sqrt V,\quad b=B/y,\quad x=\sqrt{Y-b^2},
 \qquad n=N/v,\quad m=(H-bn)/x.
\]
The interval checks below give positive radicands and $b,C,m>0$. Hence $bv=C$ by the compatibility equation. Take
\[
\begin{array}{lll}
 P_0=(0,0,0), &P_1=(x,b,a),& P_2=(-x,b,a),\\
 Q_0=(0,0,R), &Q_1=(0,v,R-k),&Q_2=(0,-y,R-a),\\
 M_{00}=(-m,n,R/2).
\end{array}
\]

The three within-triple contacts have squared lengths $x^2+b^2+a^2=1$ or $y^2+a^2=1$. Also $v^2+k^2=t$. The mixed spans from a central junction to an outer junction have squared length $U+1-2Ra=L$ or $U+t-2Rk=L$. For each outer pair the dot product $(P_i-P_0)\cdot(Q_j-Q_0)$ is either $bv-ak=-w$ or $-by-a^2=-w$. Substitution gives squared span $U$ in both cases.

The horizontal vectors $(-x,b),(0,v),(-m,n)$ have the required dot products $C,H,N$. Their Gram determinant vanishes, with bottom-right entry $m^2+n^2$. Replacing it by $D$ also gives zero by the first identity. Its cofactor $YV-C^2=x^2v^2$ is positive, so $m^2+n^2=D$. Both central bonds therefore have squared length $D+U/4=1$. Finally,
\[
 (P_2-P_0)\cdot(M_{00}-P_0)=H+aR/2=1/2,
 \qquad
 (Q_1-Q_0)\cdot(M_{00}-Q_0)=N+kR/2=t/2.
\]
The two remaining claimed contacts $P_2M_{00}$ and $Q_1M_{00}$ follow by expanding squared distances.

## Eight free bridges

Use the coordinate unit vectors $e_x,e_y,e_z$. Each entry below except the central one gives a direction $d$.
\[
 \begin{pmatrix}
  M_{00}\text{ fixed}&-e_z&-e_z\\
  e_z&e_y&e_x-e_y\\
  e_z&e_y&-e_x-e_y
 \end{pmatrix}
\]
For $A=P_i-Q_j$ define
\[
  h=d-\frac{d\cdot A}{A\cdot A}A,\qquad
  M_{ij}=\frac{P_i+Q_j}{2}
              +h\sqrt{\frac{1-\|A\|^2/4}{\|h\|^2}}.
\]
The projections are nonzero by interval arithmetic. Orthogonality to $A$ makes both new bonds exactly unit length.

## Auditing the remaining distances

Run the following from the repository root.

```sh
python3 -B tools/ring_packing_upper.py
python3 -B validation/test_ring_packing_upper.py
```

The replay checks the two displayed identities over the rationals. Multiplying by $(4U)^3$ clears denominators and leaves degree at most six in $w$ and three in $t$. Seven distinct $w$ values and four distinct $t$ values suffice to prove the determinant identity by polynomial interpolation. The second identity uses the seven $w$ values at $t=92/27$. The discriminant of the quadratic in $w^2$ is $13^2\cdot133033$.

The [shared interval arithmetic](../../../../../tools/ring_packing_lower.py) rounds outwards to multiples of $10^{-18}$ and uses integer square roots. It encloses all coordinates directly from the radical expressions. The algebra above establishes the exact contacts. Checking that their intervals contain one is an additional consistency check.

| Pairs or bends | Count | Certified squared distance between endpoints |
|---|---:|---:|
| Bonds | 18 | $1$ |
| Active nonbonded contacts | 5 | $1$ |
| All remaining nonbonded pairs | 82 | $>1.051$ |
| Bends, counted separately | 27 | $<3.9994$ |

The first three rows exhaust $\binom{15}{2}=105$ pairs. The fourth row covers the nine private bends and all eighteen incident bond pairs at junctions. Thus incident bonds are noncollinear. If two nonincident unit segments met, their endpoints nearest the intersection would lie at most one unit apart. Equality requires both segments to have their midpoint there and to be collinear, forcing coincident sites. The clearance rules that out. This establishes a spatial drawing with unit clearance for this specified geometric model.
