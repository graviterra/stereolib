# One missing length in a ring bridge and a cube

[Geometry studies](../) · [Download the ZIP](../../packages/universal-guard.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalGuardResults.lean)

**An exact obstruction using only bonded sites and local angles** · TetraStereo · 15 December 2026

The [single-point example with auxiliary sites, earlier ZIP](../../packages/universal-design.zip) raises a smaller question. Can an isolated irrational failure occur when every site belongs to a ring, and the only measurements are bond lengths and angles between incident bonds?

**Yes.** Seven sites suffice. With one more site the same effect occurs on the entire cube graph, with all twelve bonds arbitrarily close to unit length and all 24 incident angles arbitrarily close to right angles. The missing point occurs when a four-membered ring becomes square. A strict local angle condition excludes that configuration.

This is an exact geometric result. The strict cutoff is an input to the model. There is no claim that a real molecule has a discontinuous energy or changes stability at that angle.

## 1. A seven-site experiment

Connect two sites $X,Y$ by the three paths

$$
 X-B-Y,\qquad X-C-Y,\qquad X-U-A-V-Y.
$$

This is the bicyclo[3.1.1]heptane skeleton. The two short paths form a four-membered ring. Each short path and the long path form a six-membered ring. All bonds have length 1 except $AV$, of ordinary length $r$. Use the interval

$$
                47/50\le r\le24/25.
$$

Require all three pairwise angles at $X$ and all three at $Y$ to be right angles. At $A$ and $B$ require

$$
    \cos\angle UAV=-1/20,\qquad 0<\cos\angle XBY<1/50.
$$

**Result.** A drawing exists throughout this interval except at

$$
                       r_*=\frac{\sqrt{401}-1}{20}.
$$

The same answer holds if we also require the ordered local determinants

$$
 \det(B-X,C-X,U-X)<0,\qquad \det(B-Y,C-Y,V-Y)>0.
$$

It still holds if every nonbonded pair must be more than $7/5$ apart, if nonincident bonds must be disjoint, and if we impose the following additional angle bounds.

| Angle | Cosine |
|---|---|
| $XCY$ | $[0,1/50)$ |
| $XUA,\ YVA$ | $(-1/2,-1/3)$ |

These bounds account for all eleven angles. The handedness signs refer to the ordered neighbors displayed above. They do not presuppose an assignment of CIP priorities.

## 2. Why no other drawing rescues the missing length

Write $R=1/\sqrt2$. The right angles at $X,Y$ give $BC=\sqrt2$. Place the midpoint of $BC$ at the origin and put $B=Re,\ C=-Re$ for a unit vector $e$. Then $X=Rx,\ Y=Ry$, where $x,y$ are unit vectors perpendicular to $e$. In their plane let $Jz=e\times z$. The remaining right angles imply

$$
 U=Rx+\sigma Jx,\qquad V=Ry+\tau Jy,\qquad \sigma,\tau\in\{-1,1\}.
$$

Put $g=x\cdot y,\ t=x\cdot Jy$. We have $g^2+t^2=1$ and

$$
 XY^2=1-g,\qquad \cos\angle XBY=(1+g)/2.
$$

The bend at $A$ fixes the squared distance $UV^2=d^2=1+r^2+r/10$, which equals 2 precisely at $r_*$ for positive $r$.

* If $\sigma=\tau$, then $UV^2=3XY^2$. The upper bound on the cosine at $B$ gives $XY^2>49/25$, incompatible with $UV^2=2$.
* If $\tau=-\sigma$, expansion gives $UV^2=3+g+2\sqrt2\,\sigma t$. At $UV^2=2$ this forces $8(1-g^2)=(1+g)^2$, hence $(1+g)(7-9g)=0$. The only possible cosines at $B$ are 0 and $8/9$. Both are excluded.

The second root matters. Without some upper bound on the cosine, the four-cycle could fold sharply onto itself. The clearance condition $XY>7/5$ suffices in place of the upper angle bound. The argument used no prescribed hands.

## 3. Drawings on both sides

We prove a family version. For any integer $n\ge20$, set $\cos\angle UAV=-1/n$ and let

$$
 I_n=\left[1-\frac{6}{5n},\,1-\frac{4}{5n}\right],\qquad
 d=\sqrt{1+r^2+2r/n}.
$$

At $n=20$ these are exactly the data above. The excluded length is

$$
                  r_n=\frac{\sqrt{n^2+1}-1}{n}.
$$

It lies strictly inside $I_n$, since $0<\sqrt{n^2+1}-n=1/(\sqrt{n^2+1}+n)<1/5$. It is irrational because $n^2<n^2+1<(n+1)^2$. The argument in Section 2 applies unchanged when $d^2=2$.

Define

$$
 \begin{aligned}
 s&=\frac{d-\sqrt{3-d^2/2}}{3}
   =\frac{d^2-2}{2(d+\sqrt{3-d^2/2})},&
 c&=\frac{d-2s}{\sqrt2},\\
 m&=d/2=Rc+s,& y_0&=c-Rs,\\
 q&=\frac{1+r/n}{d},& h&=2/5,\qquad k=\sqrt{1-q^2-h^2}.
 \end{aligned}
$$

Then $c^2+s^2=1$ by substitution. Use the following coordinates.

| Site | First coordinate | Second coordinate | Third coordinate |
|---|---:|---:|---:|
| $B,C$ | $0$ | $0$ | $\pm R$ |
| $X,Y$ | $\pm Rc$ | $-Rs$ | $0$ |
| $U,V$ | $\pm m$ | $y_0$ | $0$ |
| $A$ | $m-q$ | $y_0+h$ | $k$ |

The first site in each pair takes the positive sign. The vectors $U-X=(s,c,0)$ and $V-Y=(-s,c,0)$ have unit length and are normal to the corresponding pairs of bonds. The ordered determinants are exactly $-1,+1$. The choice of $q$ gives $AU^2=1$ and $AV^2=1+d^2-2dq=r^2$. The law of cosines gives the specified bend at $A$. Direct dot products give

$$
 \begin{aligned}
 \cos\angle XBY=\cos\angle XCY&=s^2,\\
 \cos\angle XUA&=qs-hc,\\
 \cos\angle YVA&=((d-q)s-hc)/r .
 \end{aligned}
$$

Thus the same quadratic contact with the right-angle boundary occurs at both short bridges. The parameter $s$ changes sign through zero. The square $s^2$ touches zero and returns to positive values. This explains the isolated failure.

### Uniform bounds

All decimal bounds below are exact rationals. Since $|r+1/n-1|\le1/(5n)$, we have $|d^2-2|\le2/(5n)+1/n^2\le0.0225$. In particular

$$
 1.4<d<10/7,\quad |s|<0.005,\quad c>0.999975,\quad
 0.7<q<0.75,\quad 0<k<0.592 .
$$

For the bound on $s$, both summands in the rationalized denominator exceed $1.4$. The bounds on $q$ use $1<1+r/n<1.05$. The angle formulas now give $s^2<1/50$, with equality to zero only at $r_n$. Both remaining cosines are strictly between $-1/2$ and $-1/3$, since the two numerators are between $-0.405$ and $-0.394$ and $0.94\le r<1$.

Here are all thirteen nonbonded pairs.

| Pairs | Lower bound or exact distance |
|---|---|
| $BC,BU,BV,CU,CV$ | $\sqrt2$ |
| $XY,UV$ | $\sqrt2\,c,\ d$ respectively |
| $XV,YU$ | Squared distance $(d-s)^2+c^2>1.4^2$ |
| $AX,AY$ | Squared distance at least $1+0.94^2+2(0.94)/3>1.4^2$ by the angles at $U,V$ |
| $AB,AC$ | Squared distance greater than $1.396^2+0.115^2>1.4^2$, since $y_0+h>1.396$ and $R-k>0.115$ |

The first four edges project onto the boundary of a convex quadrilateral in the first and third coordinates. Their interiors have nonzero third coordinate. The segments $XU,YV$ have zero third coordinate and lie on opposite sides of the first-coordinate origin. The interiors of $UA,VA$ lie strictly above all earlier sites in the second coordinate. These two segments meet only at $A$. This proves disjointness without relying on a sampled drawing.

## 4. All twelve bonds of a cube

The same obstruction survives completion to the cubane carbon skeleton. Add the unit bond $AB$ and one new site $D$ with unit bonds $CD,UD,VD$. The bottom square in the limiting drawing has cyclic order $X,B,Y,C$, the top square $U,A,V,D$. The four remaining edges join corresponding vertices. Every site has degree three.

**Cube result.** For every integer $n\ge1000$, the same length interval $I_n$, right angles at $X,Y$, bend at $A$ between $U,V$, and strict test at $B$ give the same single exception $r_n$. This remains true with all 24 bond-angle cosines required to lie in $(-1/60,1/60)$, all nonbonded distances greater than $1.4$, and nonincident bonds disjoint. The cosine band puts every bend within one degree of a right angle. By increasing $n$ the angle and length deviations can be made arbitrarily small.

The impossibility at $r_n$ follows by deleting the extra bonds and site. For existence we keep $B,C,X,Y,U,V$ as before. We change the height of $A$, so the additional angle bands at $U,V$ specific to the seven-site drawing no longer apply.

Use points of the form

$$
              (x_0,y_0+H,\epsilon K)
$$

with the following data.

| Site | $x_0$ | $\epsilon$ | $L$ | $W$ |
|---|---:|---:|---:|---:|
| $A$ | $m-q$ | $+1$ | $1-q^2$ | $(r/n-1)/2$ |
| $D$ | $0$ | $-1$ | $1-m^2$ | $m^2-1$ |

Each new point is the intersection of three spheres. Distances to $U,V$ give $x_0$ and $H^2+K^2=L$. Its remaining unit bond, to $B$ or $C$, gives $y_0H-RK=W$, using $m^2+y_0^2=3/2$. Write

$$
 P=y_0^2+R^2,\qquad T=\sqrt{PL-W^2}.
$$

Choose

$$
         H=\frac{Wy_0+RT}{P},\qquad K=\frac{-RW+y_0T}{P}.
$$

These formulas solve both equations. As $n$ increases, uniformly for $r\in I_n$, we have $s\to0,\ c\to1,\ m,q\to R,\ y_0\to1,\ L\to1/2,\ W\to-1/2$. Consequently $T\to R>0$, and $(H,K)\to(0,R)$. The intersections stay transverse. The limiting coordinates are exactly those of a unit cube.

For an explicit estimate at $n\ge1000$, use $|d^2-2|\le0.000401$ in the same formulas. They give

$$
 \begin{gathered}
 |d-\sqrt2|<0.00015,\quad |s|<0.00008,\quad |1-c|<10^{-8},\\
 |m-R|<0.0001,\quad |q-R|<0.001,\quad |y_0-1|<0.0001,\\
 |P-1.5|<0.0003,\quad |L-0.5|<0.0015,\quad |W+0.5|\le0.0005 .
 \end{gathered}
$$

For both rows $|PL-W^2-0.5|<0.003$, hence $|T-R|<0.0022$. Substituting into the two numerators and using $P>1.4997$ gives $|H|<0.0016,\ |K-R|<0.002$. Every site moves less than $0.004$ in Euclidean distance from its limiting position. Every point on an edge obeys the same bound by affine interpolation.

The limiting nonbonded distances are at least $\sqrt2$, and nonincident cube edges are at least one unit apart. Subtracting $0.008$ preserves both required inequalities. Every outgoing edge vector differs by less than $0.008$ from a unit vector of the cube. At any site the limiting vectors are perpendicular, so every incident angle satisfies

$$
        |\cos\theta|\le\frac{2(0.008)+0.008^2}{(1-0.008)^2}<1/60.
$$

The same uniform convergence gives any smaller positive angular tolerance for sufficiently large $n$.

## 5. Interpretation and evidence

No auxiliary sites encode arithmetic in these two examples. The cube has the connectivity of the eight carbons of cubane, with one edge varied independently. Its bonds are labeled, and the modeled angles are exact geometric conditions. The calculation does not specify hydrogens, an energy surface, experimental uncertainty, stereogenicity of a labeled site or a route to a molecule.

The failure arises from the strict lower bound on $\cos\angle XBY$. Allow equality at zero and the displayed drawing works at the exceptional point as well. A small positive margin in place of zero excludes a neighborhood. Indeed, even the closed band $[\epsilon,1/50]$ with $\epsilon>0$ excludes all roots in Section 2. The possible values of $UV^2$ in that calculation form a compact set, since the sign choices are finite and $(g,t)$ ranges over a closed subset of the unit circle. This set therefore misses a neighborhood of 2. The isolated failure depends on how the experimental question is idealized. No collision occurs, and no chemical instability has been established.

The [seven-site compiler](../../../../tools/ring_square_bridge.py) emits the $n=20$ instance with both local hands. The option `--screen` adds all three remaining angle bands, thirteen nonbonded bounds and seventeen segment tests. Sections 1–4 give written proofs. The all-angles cube extension is a separate deduction from the seven-site geometry. The [general inverse-design method, earlier ZIP](../../packages/universal-design.zip) explains how to decide quantified questions of this kind in the specified real algebraic model.

## 6. A forced reversal without the strict angle test

Remove the test on $\angle XBY$. Keep the lengths, the six right angles at $X,Y$, the specified bend at $A$, the ordered hands $(-,+)$ and the single clearance $XY\ge1$. **Every length in $I_n$ now works. At each length, every drawing gives the same sign for the pucker of the four-membered ring.** The continuous drawings of the seven-site bridge ($n\ge20$) and the cube ($n\ge1000$) pass through a square at $r_n$.

Measure the pucker of the ordered ring $X,B,Y,C$ by the signed volume factor $W_p=\det(B-X,C-X,Y-X)$ and put $w=\cos\angle XBY$. In Section 2 the hands give $\sigma=1,\ \tau=-1$. Since $(B-X)\times(C-X)=-Jx$, we have $W_p=R\,x\cdot Jy$. Consequently

$$
 W_p^2=2w(1-w),\qquad
 \Delta=r^2+2r/n-1=UV^2-2=2w+4W_p .
$$

The clearance gives $0\le w\le1/2$, so $w\le W_p^2\le |W_p|$. Thus $\Delta$ and $W_p$ have the same sign, including zero. At zero, $w=0$ forces $y=-x$, giving a square. Below $r_n$ the pucker is negative and above it positive. No rational length sees the planar state. The volume crosses zero to first order while the cosine touches zero to second order. Indeed $|\Delta|\ge2|W_p|$ and $w\le W_p^2$, so

$$
 \lim_{r\to r_n}\frac{W_p}{r-r_n}=\frac{r_n+1/n}{2},
 \qquad
 \lim_{r\to r_n}\frac{w}{(r-r_n)^2}=\frac{(r_n+1/n)^2}{8}.
$$

Reflection reverses both hands and the signed pucker. Even without prescribing hands, equal hands are impossible here because they would give $UV^2=3XY^2\ge3$. The sign of $-\det(B-X,C-X,U-X)\,W_p$ therefore records the same transition in either mirror image. This is an ordered geometric measurement. It assigns no IUPAC stereodescriptor and makes no prediction of a kinetic barrier.

## 7. Sharp uniform cutoffs and proof coverage

The elementary estimate in Section 4 was chosen for transparency. The [exact interval replay](../../../../validation/check_ring_cube_bounds.py) gives smaller, sharp integer cutoffs for the specified family. The threshold applies to the **whole interval** $I_n$. At the exceptional length the drawing is for the clearance version only.

| Requested conditions | First integer from which the construction works uniformly | Obstruction one step earlier |
|---|---:|---|
| Basic 22 rows, or the version replacing the strict bend by $XY\ge1$ | 3 | At $n=2$ the lower endpoint gives $AV=2/5$ and $AB+AV<\sqrt2=BV$ |
| Also all 24 absolute bend cosines below $1/60$, all 16 nonbond distances above $7/5$, and disjoint nonincident edges | 73 | At $n=72$ the lower endpoint forces $\lvert\cos BAV\rvert=119/7080=1/60+1/7080$ |

The limiting angle follows from the right angle at $Y$, which fixes $BV^2=2$. The unit bond $BA$ then gives $\cos BAV=(r^2-1)/(2r)$ in **every** drawing. Its magnitude increases as the lower endpoint decreases. For the first row the exceptional root is interior from $n=3$ onward because $\sqrt{10}-3<1/5$ and $\sqrt{n^2+1}-n$ decreases. The obstruction at $n=2$ already prevents the requested behavior. These are cutoffs for the stated inequalities, not chemical limits.

For the enclosures set $t=1/n$, $v=(r+t-1)/t$. The rectangle $0\le t\le1/N$, $|v|\le1/5$ covers the whole parameter range for $n\ge N$, including its limit. Use $d^2=2+2tv+(tv)^2-t^2$. The basic replay covers 64 closed rectangles. It checks positivity of the cap radicands, vertex displacement below $1/2$, the upper angle guard, and $XY>1$. The screened replay uses 55 closed rectangles after subdivision. It bounds all incident dot products and nonbond distances directly. Vertex displacement below $1/16$ and the separating axes of the limiting cube protect all 42 nonincident segment pairs. A separate enclosure checks $0.999\le r\le1$ and $0\le t\le0.001$ independently. At $t=0,r=1$ the limiting cube, like the other planar points, fails the strict guard.

The calculation uses rational interval operations, with rational lower and upper bounds for square roots obtained by integer square root. It relies on the exact construction identities in Sections 3–4, including $\cos XBY=s^2$. Interval overestimation alone cannot decide the strict lower angle test arbitrarily near a double zero.

[Lean's spatial series](../../../../TetraStereo/Combinatorics/UniversalGuardTurn.lean) proves uniform existence for all sufficiently large $n$, even with any additional condition satisfied on a neighborhood of the ideal cube. It also proves the forced signs for all admissible poses. [The strict scene](../../../../TetraStereo/Combinatorics/UniversalGuardScene.lean) and [the clearance scene](../../../../TetraStereo/Combinatorics/UniversalGuardScreen.lean) are related to the coordinate compiler. The latter proof includes necessity of $n\ge73$ for the extra angle at the lower endpoint in the range $n\ge20$. The explicit sufficiency cutoffs in the table come from the independent arithmetic replay.

The [interval tool](../../../../tools/ring_cube_interval.py) accepts integer $n\ge3$. For a closed interval $[l,h]\subset I_n$ the strict scene works throughout exactly when

$$
          h^2+2h/n<1\quad\text{or}\quad 1<l^2+2l/n .
$$

The function is strictly increasing on positive lengths. A [fixed circuit](../../../../TetraStereo/Combinatorics/UniversalGuardBits.lean) uses these two comparisons on padded rational inputs $l,h,1/n$. The circuit has a quadratic gate bound in the padded width for this fixed expression. The formal semantic theorem uses the asymptotic spatial series, with the input range and width as promises. Parsing, setting the range and the Python runtime lie outside that circuit. The [seven-site replay](../../../../validation/check_ring_square_bridge.py) independently reduces polynomial identities and uses 16 subintervals at $n=20$. For the exhibited seven-site family the minimum distance between nonincident segments equals $AV$.

[Which tests certify all lengths?](README.md) · [The number-base effect](guard-precision.md)
