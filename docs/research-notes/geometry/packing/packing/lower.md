# One bridge forces the sharp angular error

[Geometry studies](../../) · [Download the ZIP](../../../packages/universal-packing.zip) · [Study](../README.md) · [Replay guide](../replay.md) · [Proof entry point](../../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean)

[All-site packing](../README.md) · [Junctions alone, prior ZIP](../../../packages/universal-hinges.zip) · [Integer replay](../../../../../tools/ring_packing_lower.py)

Let $P_0,P_1,P_2$ and $Q_0,Q_1,Q_2$ be two triples in three dimensions with distances at least one within each triple. A bridge for $P_i,Q_j$ is a point at distance one from both endpoints and at least one from each of the other four junctions. Allow each pair to choose its bridge independently. Even in this relaxation there is an obstruction.

**Theorem.** If all nine pairs admit bridges, the maximum absolute error in the bridge cosines from $-1/3$ is at least
\[
  \boxed{\delta_* = \frac14\sqrt{\frac{4751-13\sqrt{133033}}{162}}}
  =0.0602861325358126\ldots .
\]
At equality the six junctions and one specified bridge are rigid up to isometry and relabelling. The [packing construction](../README.md) attains the bound with simultaneous clearance among **all** sites.

The proof below is computer-assisted. It reduces a spatial problem to two scalar inequalities on a five-dimensional box, then proves that they can hold together only at one point. The executable part bounds the functions and their derivatives by integer arithmetic. The geometric arguments and the algebraic identities are given here.

## A distinguished pair

Put $w=4\delta_*$, $U=8/3+w/2$, $L=U-w$. We have $.241<w<.242$, $2.546<L<U<2.788$ and $1.595<\sqrt L<\sqrt U<1.67$. All terminating decimals used for bounds are rationals. It suffices to analyze drawings with every squared cross distance in $[L,U]$ since a bridge with end separation $r$ has cosine $1-r^2/2$.

Use the common direction from the [six-point argument, prior ZIP](../../../packages/universal-hinges.zip). Each triple spans a plane. Otherwise, for the collinear triple, averaging the squared distances from its two ends to any opposite site with weights interpolating its middle site adds the product of the intervening lengths to the middle squared distance. This product is at least one and the interval has width $w<1$. The two planes have a common unit direction $e$. In each triangle project perpendicular to $e$ within the plane. The middle projected vertex aligns along $e$ with a convex combination of the other vertices. Call the two middle vertices $P_0,Q_0$.

Write $v=Q_0-P_0$, $d=\|v\|^2$, $r_i=P_i-P_0$, $t_j=Q_j-Q_0$ for $i,j=1,2$. Choose the sign of $e$ so that for probability weights
\[
 \sum_i\lambda_i r_i=ae,\qquad \sum_j\mu_j t_j=-be,\qquad a,b>0 .
\]
Indeed, for every opposite point $Z$ the inequality $\|P_i-Z\|^2-\|P_0-Z\|^2\le w$ gives $2r_i\cdot(Z-P_0)\ge1-w$. This and its counterpart for the other side force opposite directions. Average over both sets of outer points to obtain
\[
 2a(v\cdot e-b)\ge1-w,\qquad 2b(v\cdot e-a)\ge1-w.
\]
Also $|r_i\cdot t_j|\le w$ by the alternating sum of four squared cross distances, so $ab\le w$. Thus $m=\min(a,b)\le\sqrt w$, $m(1.67-m)>(1-w)/2$ and
\[
 .27<a,b<.9,\qquad v\cdot e\ge m+(1-w)/(2m)\ge(1+w)/(2\sqrt w)>1.26 .
\]
In particular all four weights are positive.

## Why the four projected rays alternate

Project the four outer displacements perpendicular to $v$. For one pair of them use the five squared distances
\[
 s=\|r_i\|^2,\quad t=\|t_j\|^2,\quad
 x=\|v-r_i\|^2,\quad y=\|v+t_j\|^2,\quad d=\|v\|^2.
\]
Write $D=\sqrt d$ and let $\alpha=(s+d-x)/(2D)$, $\beta=(t+d-y)/(2D)$. The axial components of $r_i,t_j$ are $\alpha,-\beta$. Their projected lengths are $X=X(s,x,d)=\sqrt{s-\alpha^2}$ and $Y=X(t,y,d)=\sqrt{t-\beta^2}$.

Both lengths exceed $.9$. If $X\le.9$, then $\alpha\ge\sqrt{1-.9^2}>.43$. Since $(D-\alpha)^2=x-X^2>2.546-.81$, this forces $\alpha>2.91$. Then $e\cdot r_i\ge \alpha(v\cdot e)/D-X>.9$, whereas averaging the cross dot products gives $e\cdot r_i\le w/b<.9$. The same reasoning applies on the other side.

The projected dot product is bounded below by
\[
 C(s,t,x,y,d)=\alpha\beta+(x+y-d-U)/2
 =\frac{(s-x)(t-y)/d+s+t+x+y-d-2U}{4}.
\]
Equality holds exactly when $\|P_i-Q_j\|^2=U$. For fixed $x,y,d$ this increases with $s,t\ge1$. At $s=t=1$ it increases with $x,y$ and decreases with $d$, so
\[
 C\ge C(1,1,L,L,U)=\frac{(1+w)^2}{4U}-w>-.104 .
\]
Thus every cross angle between projected rays has cosine greater than $-.104/.9^2>-.13$, and hence is less than $M=3\pi/5$.

The two projected weighted means are $ae_\perp,-be_\perp$. Their dot product is at least $-.104$ so each squared norm is at most $.104(.9/.27)<.347$. The two rays on the same side make an angle greater than $\pi/2$. Otherwise their weighted mean would have squared norm at least $.9^2/2$. The four rays span the plane, since collinearity would force opposite cross rays. A strictly positive weighted sum of the four projected vectors is zero, so no empty angular gap reaches $\pi$.

If a $P$ and a $Q$ ray coincide, order the tied arguments so the two $P$ rays are consecutive. This is possible since no two rays on the same side coincide. The complementary arc below includes its endpoints. Suppose the two $P$ rays are consecutive, with empty gap $A\in(\pi/2,\pi)$. Give them arguments $0,A$. A $Q$ ray in the complementary arc must be within $M$ of both. Its argument can lie in $[A,M]$ or $[2\pi+A-M,2\pi]$ only when $A\le M$. The other possibility is $[2\pi-M,A+M]$, requiring $A\ge2\pi-2M>M$. In the first case all four rays lie in an arc of length $2M-A<\pi$. In the second the two $Q$ rays are separated by at most $2M-\pi<\pi/2$. Both are impossible. This proves alternation.

In fact $s,t<9/2$. If $s\ge9/2$, then
\[
 C(s,t,x,y,d)\ge C(9/2,1,L,L,U)+.38(t-1)>.285\sqrt t .
\]
Here $\partial_t C\ge(4.5-.242)/(4\cdot2.788)>.38$ at $s=9/2$, and $C(9/2,1,x,y,d)$ is minimized at $L,L,U$ by the displayed formula. Since $X\le\sqrt{x}<1.67$, $Y\le\sqrt t$, the two gaps incident to this ray have cosine greater than $.13$. The two other gaps have cosine greater than $-.13$. Their sum cannot reach $2\pi$. The other side is identical.

## Two necessary inequalities

All four gaps now join opposite triples. The bridge at $P_0,Q_0$ lies a distance $\rho=\sqrt{1-d/4}$ from the axis in the midplane. Its direction lies in some gap. Select the corresponding two outer vertices and use $s,t,x,y,d$ as above, exchanging sides if needed so $s\le t$.

Define
\[
 f(s,t,x,y,d)=\frac{C(s,t,x,y,d)}{X(s,x,d)X(t,y,d)},\qquad
 h(s,x,d)=\frac{s+x-d}{4\rho X(s,x,d)}.
\]
The actual gap cosine is at least $f$. The cosine of the angle between the bridge direction and the first outer ray must be at most $h$, by expanding the unit-clearance inequality. Use the corresponding expression for the second ray. Set
\[
 p=\min(1/2,f(s,t,x,y,d)),\quad
 q=\min(1/8,f(t,1,y,L,U)),\quad
 r=\min(1/8,f(s,1,x,L,U)),\quad
 z=\min(1/8,f(1,1,L,L,U)).
\]
These are lower bounds on the four gap cosines. For $q,r,z$ this also uses monotonicity of the clipped cosine in the **omitted** site, proved below. Put $A=\min(1,h(s,x,d))$, $B=\min(1,h(t,y,d))$. Write $S(c)=\sqrt{1-c^2}$ and $J(a,b)=aS(b)+bS(a)$. Two necessary conditions are
\[
 \mathcal B=J(p,q)+J(r,z)\le0,\qquad
 \mathcal G=p-AB+S(A)S(B)\le0.
\]
Indeed the four upper gap angles $\arccos p,\ldots,\arccos z$ must sum to at least $2\pi$. Each is between $\pi/3$ and $3\pi/5$. The sum of the sines of the two pair sums is therefore nonpositive by the sum-to-product identity. The second condition says the chosen gap must accommodate the two forbidden half-angles $\arccos A+\arccos B$. The bridge may just touch a boundary.

### Eliminating the other two vertices

Throughout $1\le s,t\le 9/2$ and $L\le x,y,d\le U$, the lengths $X,Y$ lie between $.9$ and $1.67$. In fact $X^2$ increases with $s,x$ and decreases with $d$ since $|s-x|<d$, and likewise for $Y^2$. The quantity $C$ increases in $s,t,x,y$ and decreases in $d$.

To eliminate an omitted vertex, first decrease $t$ to one, then $y$ to $L$, then increase $d$ to $U$. Each step can only decrease $\min(f,1/8)$. It suffices to check derivative signs where $f\le1/8$. The sign of $\partial_t f$ is that of
\[
 \alpha/X-f(D-\beta)/Y .
\]
It is positive since $\alpha/X\ge(1-.242)/(2\cdot1.67)>.226$ using $X\le\sqrt s$, while $(D-\beta)/Y<(1.67-.226)/.9$. At $t=1$ the sign of $\partial_y f$ is that of
\[
 (D-\alpha)/X-f\beta/Y .
\]
It is positive since $(D-\alpha)/X>(2\cdot2.546-4.5)/(2\cdot2.788)>.10$ while $\beta/Y<1.242/(2\cdot1.595\cdot.9)<.44$. Finally
\[
 \partial_d C=-\tfrac14(1+(s-x)(t-y)/d^2)<-.10,\qquad
 -1/4\le\partial_d(X^2),\partial_d(Y^2)\le0.
\]
Thus $XY\partial_d f<-.10+(X/Y+Y/X)/64<0$. For the opposite gap $z$ eliminate both vertices in succession. These inequalities are strict whenever the clip is inactive.

## The one surviving point

Write $T=92/27$. The only possible values of the chosen five squared distances are
\[
 (s,t,x,y,d)=(1,T,L,L,U).
\]
First check that both scalar inequalities are equalities here. For this calculation write
\[
 Y_0=1-\frac{(1+w)^2}{4U},\quad V=T-\frac{(T+w)^2}{4U},\quad
 B_0=w-\frac{(1+w)^2}{4U},\quad C_0=\frac{(1+w)(T+w)}{4U}-w .
\]
All four quantities are positive. Direct expansion gives
\[
 Y_0 C_0^2-B_0^2 V=\frac{65(81w^4-4751w^2+276)}{972(3w+16)^2}=0.
\]
Thus $p=q=-r=-z$ and $\mathcal B=0$. For the bridge write $H=(1-w)/4$, $N=(T-w)/4$, $D_0=1-U/4$. Treating $T$ temporarily as a variable gives the identity
\[
 \det\begin{pmatrix}Y_0&C_0&H\\ C_0&V&N\\ H&N&D_0\end{pmatrix}
 =-\frac{(T-w^2)(27T-92)}{24(3w+16)} .
\]
At $T=92/27$ the determinant vanishes. Since $HN>D_0 C_0$, its expansion gives $AB-p=S(A)S(B)$, hence $\mathcal G=0$. No clip is active at this point.

For a neighbourhood extending $.001$ in each coordinate, intersected with the original box, the integer replay checks the following partial derivative signs by the product, quotient and square-root rules.

| Function | $s$ | $t$ | $x$ | $y$ | $d$ |
|---|---|---|---|---|---|
| $\mathcal B$ | $+$ | $+$ | $+$ | $+$ | $-$ |
| $2\mathcal B+\mathcal G$ | $+$ | $-$ | $+$ | $+$ | $-$ |

As $s\ge1$, $x,y\ge L$ and $d\le U$, the first row forces $t\le T$. With that extra inequality the second row forces all five coordinates to equal their specified values. This addresses arbitrarily small departures from equality.

### The finite check away from equality

From the project root run

```sh
python3 -B tools/ring_packing_lower.py
python3 -B -m unittest validation.test_ring_packing_lower
```

The [replay](../../../../../tools/ring_packing_lower.py) uses closed intervals with integer endpoints in units of $10^{-18}$. It encloses the width radical and all arithmetic outwards, including square roots by integer square root. It starts from $[1,9/2]^2\times[L,U]^3$, trims by $s\le t$, and bisects any unresolved box along its largest weighted width, counting each of the three span coordinates twice for this choice. Both children contain the cutting plane.

For a gap cosine, take the least numerator $C$ by monotonicity and choose the least product of lengths for a negative numerator or the greatest product otherwise. For an upper bound on $h$, first increase $s,x$ to their upper endpoints. The signs of the two partials are those of $2x(s+d-x)$ and $2s(x+d-s)$, both positive. Then take the least $d$ in the numerator and the greatest $d$ in the denominator. These bounds relax the gap and bridge conditions. In particular the computed upper gap angles remain within the decreasing part of sine for each pair sum. A strictly positive lower bound on either relaxed function excludes the entire box.

| Reason for ending a branch | Leaves |
|---|---:|
| $s>t$ | 2 |
| Angular sum too small | 1,198 |
| Bridge gap too small | 775 |
| Inside the derivative neighbourhood | 18 |
| Total | 1,993 |

## What equality fixes

At the surviving point the four upper gap angles sum to exactly $2\pi$, so every actual gap attains its bound. All clips are inactive there. Strictness in the omitted-site inequalities forces the other two squared radii to be one and their mixed spans to be $L$. Equality in the dot product bounds forces all four outer cross spans to be $U$. Thus the squared cross-distance matrix, after relabelling, is
\[
 \begin{pmatrix} U&L&L\\ L&U&U\\ L&U&U\end{pmatrix}.
\]
No smaller tolerance can contain it. The chosen bridge gap equals the sum of the two forbidden half-angles, so that bridge touches the two corresponding outer vertices. The axial coordinates, projected radii and all cyclic angles now fix the six junctions and this bridge up to isometry. This leaves the eight remaining bridge choices outside the rigidity claim. The result concerns unit bonds and specified distance constraints, with no assumptions about electronic stability or experimental accessibility.
