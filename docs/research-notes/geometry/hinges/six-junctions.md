# Nine almost equal distances in three dimensions

[Geometry studies](../) · [Download the ZIP](../../packages/universal-hinges.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalHingeResults.lean)

**How much room does a ring cage need?** · TetraStereo research note · 15 December 2026

[Rotate the six junctions and move the tolerance](bridge-clearance.html) · [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalHingeResults.lean) · [Reproduction package](replay.md)

Take two triples of junctions. Join every member of the first triple to every member of the second through a separate bridge atom. Each of the eighteen bonds has unit length. There are fifteen sites, nine bridge bends and four independent cycles. How much must the bridge angles depart from the tetrahedral angle before the six junctions can stay one bond length apart?

**The exact answer in cosine units is $(\sqrt{178}-13)/12 = 0.02847200534\ldots$.** A common spatial drawing exists at equality. This is a threshold on the *largest absolute cosine error*, with freedom to choose different angles at different sites. The drawing has distinct sites and disjoint nonincident bonds. The clearance test covers the fifteen pairs of junctions. It does not give the other nine atoms radii or constrain the angles at the junctions.

The [unit-clearance theorem](../../../../TetraStereo/Combinatorics/UniversalHingeCutoff.lean) is a consequence of an extremal problem which makes no reference to chemistry.

## Six points in a spherical shell

Let $P,Q$ be triples in $\mathbb R^3$. The nine squared cross distances lie in $[R^2-h^2,R^2]$, where $R,h>0$. Let $c$ be the least distance between **any two** of the six points. Write $t=\min(h,R/2)$. Then

\[
\boxed{\max c^2=2Rt-t^2.}
\]

The [Lean theorem](../../../../TetraStereo/Combinatorics/UniversalHingeExtremum.lean) quantifies over all real parameters and gives existence for every nonnegative squared clearance up to this bound. No conditions on the planes of the triples are needed. For $h=0$ six distinct points are impossible. This last fact is the classical three-dimensional unit-distance obstruction for $K_{3,3}$, discussed by [Erdős, Harary and Tutte](https://www.renyi.hu/~p_erdos/1965-09.pdf#page=2). [Pach, Radoičić and Vondrák](https://cims.nyu.edu/~pach/publications/distances040805.pdf) study the many-point problem of nearly equal distances in separated sets. We have not established priority for the fixed six-point formula.

### Why the bound is sharp

Set $x=\sqrt{2Rt-2t^2}$. Take

\[
 P=\{(0,0,0),(\pm x,0,t)\},\qquad
 Q=\{(0,0,R),(0,\pm x,R-t)\}.
\]

The two triples lie on perpendicular circular arcs. The central pair and the four outer-to-outer pairs have squared distance $R^2$. The four mixed pairs have squared distance $R^2-t^2$. Each central site is at squared distance $2Rt-t^2$ from its own outer sites. The two remaining squared distances are $4x^2$. Since $2t\le R$, no pair is closer than the proposed bound. [Coordinate calculation](../../../../TetraStereo/Combinatorics/UniversalHingeArcGeometry.lean)

### Why a better arrangement is impossible

Suppose first $2h\le R$. It suffices to impose $c$ within each triple. We may assume $c^2>h^2$, since otherwise the bound follows immediately.

1. **The two planes share a direction.** Three collinear sites in one triple would put the middle site between two others. For any site of the opposite triple, the weighted average of the squared distances to the two ends exceeds the squared distance to the middle by the product of the two intervening lengths. That product is at least $c^2$, beyond the allowed width. Each triple therefore spans a plane. Their direction spaces in three dimensions share a line. In each triangle project perpendicular to that line within the plane. The vertex with middle projected coordinate can be joined to a convex combination of the other two along the common direction. Include ties. Call the vertices $X,Y$, the combinations $X+A,Y+B$, and the lengths $a=\|A\|$, $b=\|B\|$. The vectors are parallel or antiparallel.

2. **A product bound follows from the same nine distances.** For two probability distributions on the triples let $D$ denote the average squared cross distance with the two choices made independently. Use point masses at $X,Y$ and the two convex weights for the opposite edges. The alternating sum of the four resulting $D$ values equals $\pm2A\cdot B$ up to the order of subtraction. Each average lies in a single interval of width $h^2$. Thus $ab\le h^2$. In Lean a dependence of the six vectors $(P_i,1,0),(-Q_j,0,1)$ gives the [balanced weights](../../../../TetraStereo/Combinatorics/UniversalHingeClearanceEnergy.lean). The [width argument](../../../../TetraStereo/Combinatorics/UniversalHingeWidth.lean) rules out the zero common vector.

3. **The directions must oppose each other.** For every $Z\in Q$, average the identity for $\|P_i-Z\|^2-\|X-Z\|^2$ over the opposite edge of $X$. Its average is at most $h^2$, and the average of $\|P_i-X\|^2$ is at least $c^2$. Hence $2A\cdot(Z-X)\ge c^2-h^2>0$. The same argument gives $2B\cdot(X-Y)>0$. Taking $Z=Y$ proves the opposite orientation. Now average over the opposite edge of $Y$ as well. This **subtracts** $2ab$, giving
   \[
   c^2-h^2\le2a(R-b),\qquad c^2-h^2\le2b(R-a).
   \]
   This extra term is what makes the estimate sharp. [Projection lemma](../../../../TetraStereo/Combinatorics/UniversalHingeWidthPole.lean) · [Opposition and averaging](../../../../TetraStereo/Combinatorics/UniversalHingeOpposite.lean)

4. **Use the smaller height.** For $m=\min(a,b)$, the product bound gives $m\le h$. The preceding estimates give $c^2-h^2\le 2m(R-m)\le 2h(R-h)$ because $h\le R/2$. This proves the claimed bound. For larger $h$, any improvement over $3R^2/4$ would put *all cross distances* in the narrower squared interval $[3R^2/4,R^2]$. Apply the first case at width parameter $R/2$. [Both upper bounds](../../../../TetraStereo/Combinatorics/UniversalHingeSix.lean)

### What equality determines

The following rigidity argument is on paper, beyond the Lean extremum. For $0<h\le R/2$, equality forces $a=b=h$. Equality in projection forces $\|X-Y\|=R$ and both vectors to lie on this axis. The alternating sum attains its full possible magnitude. Its two positive averages must be at one end of the interval and its two negative averages at the other. The central pair is long. An opposite weight cannot be concentrated on a single vertex, since that would put the vertex just $h$ from its own center. All four outer-to-outer distances must therefore be long and the mixed ones short.

The within-triple weighted averages in step 3 attain their lower bounds, so both outer sites in each triple are at squared distance $2Rh-h^2$ from their own center. Subtracting the mixed distance equation places them at axial height $h$ toward the opposite center. Their transverse components have equal nonzero length and average to zero with positive weights, hence are antipodal with equal weights. The four long cross distances between outer sites force the two transverse axes to be perpendicular. Up to rigid motion and relabelling within parts this recovers the construction. The nine private bridge atoms still have rotational freedom.

## From distances to an actual cage

For two unit bonds meeting at angle $\theta$, the squared end separation is $2-2\cos\theta$. Requiring $|\cos\theta+1/3|\le\delta$ gives the squared interval $[8/3-2\delta,8/3+2\delta]$ intersected with $(0,4)$. A bridge whose endpoints are two units apart is straight. The [fixed-junction lifting theorem](../../../../TetraStereo/Combinatorics/UniversalHingeClosed.lean) places all nine new atoms simultaneously, even if some virtual spans cross. It preserves all six endpoint coordinates.

Put $u=8/3+2\delta$ and let $s$ be the requested lower bound on **squared** junction separation. For $s\ge0$ the [complete criterion](../../../../TetraStereo/Combinatorics/UniversalHingeTrade.lean) is

| Cosine tolerance | Allowed squared clearance |
|---|---|
| $\delta\le0$ | No drawing |
| $0<\delta\le4/21$ | $s\le4\sqrt{u\delta}-4\delta$ |
| $4/21<\delta<2/3$ | $s\le3u/4$ |
| $\delta\ge2/3$ | $s<3$ |

In the first positive regime $R=\sqrt u$ and $h=2\sqrt\delta$. At $4/21$ the heights reach $R/2$ and four cross pairs join the four within-triple pairs at the minimum. At $2/3$ the upper span reaches two units. Every finite drawing has a longest span strictly below two, so $s=3$ cannot be attained. [Taking the longest span toward two](../../../../TetraStereo/Combinatorics/UniversalHingeArc.lean) reaches every smaller nonnegative clearance.

For small $c$ the required tolerance is asymptotic to $3c^4/128$. This fourth power explains why a drawing can look convincing at tiny nonzero tolerance even as its junctions collapse in triples. Setting $s=1$ gives $48\delta^2+104\delta-3\ge0$ on the first branch. The positive root is the threshold at the start of this note. The executable rational decision squares a nonnegative comparison and uses one fixed arithmetic template. Its input $\delta$ is rational. The threshold as a real number follows from the geometric formula.

## A consequence beyond cages

In a point set with minimum distance one, join any pairs in the shell $[R-\varepsilon,R]$ for $0\le\varepsilon\le R$. When $R\ge2/\sqrt3$, a $K_{3,3}$ first becomes possible at
\[
 \varepsilon_* = R-\sqrt{R^2-(R-\sqrt{R^2-1})^2}
   \sim \frac1{8R^3}.
\]
Indeed $h^2=2R\varepsilon-\varepsilon^2$ and the small root of $2Rh-h^2=1$ is at most $R/2$. Below that width every triple has at most two common neighbours. Counting triples around each vertex yields $\sum_v {d(v)\choose3}\le2{n\choose3}$. This inversion and the counting argument are paper corollaries. For smaller positive $R$ the global bound $3R^2/4<1$ already excludes the configuration.

[How the lifting proof works, what it decides for other graphs and where it stops](README.md)
