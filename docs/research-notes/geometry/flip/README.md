# Which ring constraints can hold at the same time?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-flip.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalFlipResults.lean)

*Research note · TetraStereo · 15 December 2026*

[Interactive five-site experiment](shared-face.html) · [Lean proof index](../../../../TetraStereo/Combinatorics/UniversalFlipResults.lean) · [Replay instructions](replay.md)

**The short answer depends on which distances share an atom.** In a closed chain of any length, all distances from one chosen atom can reach their separate maxima in a single configuration. Change the choice of atom for just one distance and the conclusion can fail. We give a sharp two-distance tradeoff, a criterion for orientation reversal in tetrahedral networks, and an exact embedding threshold for four-membered rings.

Throughout, a pose assigns one point in three-dimensional Euclidean space to each label. A motion is a continuous path of such assignments satisfying the specified constraints at every instant. Labels remain fixed. Distinctness, bond thickness, stereochemical assignments and energy restrictions enter only where specified. This distinction changes the conclusions, as the fourteen-carbon control below shows.

## A ring of any size with contacts from one site

Number the vertices $0,\ldots,N-1$ with $N\ge3$. Side $i$ goes from $i$ to $i+1$ modulo $N$, including the closing edge. Use **ordinary lengths** in this section. Let $0<l_i\le h_i$ bound the sides. Require $|p_i-p_0|\ge d_i$ for each label, with zero for a missing lower bound. Write

$$
T=\sum_i h_i,\qquad P_i=\sum_{j<i}h_j .
$$

The following three statements are equivalent.

1. At least one pose satisfies the bounds.
2. There is at least one pose and every pair of feasible poses can be joined while preserving the bounds.
3. For every $i$,

$$
\boxed{\quad l_i+h_i\le T,\qquad d_i\le P_i,\qquad d_i\le T-P_i .\quad}
$$

The first test compares the shortest permitted side to the longest possible return route. The other two compare a required separation with each direction around the ring. Any pose passes those tests by the triangle inequality. The difficult implication is that the upper bounds from all the different return routes are **jointly attainable**.

[Feasibility and path connectedness](../../../../TetraStereo/Combinatorics/UniversalFlipRadial.lean) · [Rational decision and arithmetic cost](../../../../TetraStereo/Combinatorics/UniversalFlipRadialMeter.lean)

### Why the separate upper bounds agree

Set $r_i=\min(h_i,T-h_i)$. If any entry changes, it was longer than all the others combined. The tests put $r$ inside the allowed intervals. This is the greatest allowable side vector in the coordinatewise order.

There is a useful identity here. Partition the side indices into *any* two groups. Replacing $h$ by $r$ leaves the smaller of the two group sums unchanged. If one group contains an entry that was shortened, that entry alone still covers the entire sum on the other side. This works for nonconsecutive groups too. The singleton partitions imply all polygon inequalities. The consecutive partitions preserve every shortest perimeter distance from vertex zero. [Partition proof](../../../../TetraStereo/Combinatorics/UniversalFlipTrim.lean)

For any positive side vector $s$ obeying the polygon inequalities, put vertex zero at the origin. Give vertex $i$ radius $\rho_i$ equal to the shorter perimeter distance to it. The two consecutive radii and their intervening edge obey the triangle inequalities. Start the first ray along the positive horizontal axis. Given its current vector $u$ of length $a>0$, next radius $b$ and side $c$, let $J$ denote a quarter turn in the plane and use

$$
m=(a^2+b^2-c^2)/2,\qquad
u'=\frac{m\,u+\sqrt{a^2b^2-m^2}\,Ju}{a^2}.
$$

The square root can vanish. There is no division by a triangle area. The final radius equals the closing side length. The construction varies continuously through all admissible positive length vectors, including equality in the polygon inequality. Applying it to $r$ gives **one planar pose attaining** $|p_i-p_0|=\min(P_i,T-P_i)$ **for all** $i$. This pose can have long straight runs and can retrace edges.

[Arc inequalities](../../../../TetraStereo/Combinatorics/UniversalFlipRadius.lean) · [Planar step](../../../../TetraStereo/Combinatorics/UniversalFlipCompass.lean) · [Continuous construction](../../../../TetraStereo/Combinatorics/UniversalFlipSection.lean) · [Optimality](../../../../TetraStereo/Combinatorics/UniversalFlipRadiusSpoke.lean)

### Why this also settles motion

For fixed positive side lengths, every feasible pose can reach the planar construction while keeping the specified lower bounds from zero. The proof triangulates the cycle at zero and adds the same unconstrained auxiliary point to every triangle. The result is a tree of tetrahedra. Each attachment face is noncollinear when its spoke is nonzero and the auxiliary point avoids its line. For any chosen triangle the auxiliary point can lie in that triangle's plane and still avoid all the finitely many forbidden lines. Thus each tetrahedron has a globally feasible flat witness. The network theorem below supplies a path. Project away the auxiliary point.

If a spoke vanishes initially, the prefix ending there is itself closed. Rotate that prefix about the coincident site until the two neighbors of the site to be moved form a right angle there. Move the site along the intersection of its two distance spheres. This opens the zero spoke without shortening any distance from the origin below its initial value. Repetition handles all collapsed spokes.

[Triangulation](../../../../TetraStereo/Combinatorics/UniversalFlipCycle.lean) · [Auxiliary point](../../../../TetraStereo/Combinatorics/UniversalFlipCone.lean) · [Opening a collapsed spoke](../../../../TetraStereo/Combinatorics/UniversalFlipSpokeOpen.lean)

For variable sides, the feasible length vectors satisfy linear inequalities in the ordinary lengths. Interpolate the length vectors and follow the continuous planar construction. Concatenating this motion with the two fixed-length motions proves the criterion. More generally, take **any** allowed set of positive length vectors, even a disconnected set. Two feasible poses are joined exactly when their length vectors are joined inside that set intersected with the polygon inequalities and both arc inequalities for every contact. The theorem reduces this question to length space. It does not give an algorithm for an arbitrary set with no effective representation.

A separate result for cyclic edges alone gives a path with an exact affine middle stage in **squared** lengths, preceded and followed by motions preserving the endpoint lengths. [Synchronized interpolation](../../../../TetraStereo/Combinatorics/UniversalFlipSegment.lean) · [Path reduction](../../../../TetraStereo/Combinatorics/UniversalFlipSidePaths.lean)

## A second contact center changes the answer

Divide the cycle at $A,B,C,D$ into four chains of equal total length $L>0$. The chains may have different numbers of sides and different individual positive lengths. Impose two nonnegative floors $|A-C|\ge u$ and $|B-D|\ge v$. Then

$$
\boxed{\text{a pose exists}\quad\Longleftrightarrow\quad u^2+v^2\le 4L^2 .}
$$

Each corner-to-corner side has length at most $L$. The quadrilateral identity bounds the sum of the squared diagonals by the sum of its four squared sides. Conversely, choose a rhombus with diagonals $u$ and $\sqrt{4L^2-u^2}$ and subdivide the four straight sides into the given chains. This proof allows degeneracy on the boundary.

At $u=v=1.5L$, either contact requirement can hold alone, but together they need $4.5L^2$ from a budget of $4L^2$. This obstruction persists under arbitrary positive subdivision of the four chains. It identifies a limit of any test that processes each contact center separately. [Lean theorem and incompatible pair](../../../../TetraStereo/Combinatorics/UniversalFlipChords.lean)

The same quarter disk describes **exact distances**, including its axes. Set $z=\sqrt{4L^2-u^2-v^2}/4$ and take

$$
A=(u/2,0,z),\quad C=(-u/2,0,z),\quad B=(0,v/2,-z),\quad D=(0,-v/2,-z).
$$

Every perimeter edge has squared length $(u^2+v^2)/4+4z^2=L^2$. Each chain can therefore be laid straight along its edge. The four corners depend continuously on the two requested lengths. At a zero chord two labels coincide. This construction selects one pose for each pair. Connectivity of every set of poses with prescribed chords is a separate question. [Exact projection and continuous corners](../../../../TetraStereo/Combinatorics/UniversalFlipChordDisk.lean)

## Four sites and seven extreme tables

Here and through the clearance calculation, all interval bounds are **squared distances**. For four ordered sites write $V=\det(B-A,C-A,D-A)$. For feasible endpoints in a box of six independent closed intervals, equal weak signs ($V_0V_1\ge0$) suffice for a path. Strictly opposite signs require a planar pose somewhere in the box.

For an array $s$ of squared distances, form the anchored matrix $G_{ij}=(s_{0i}+s_{0j}-s_{ij})/2$, $1\le i,j\le3$. It is positive semidefinite for a realization, and $\det G=V^2$. The positive semidefinite square root provides continuous coordinates. A whole-pose reflection selects the desired sign. Proper rigid motions then match both prescribed endpoint frames. This proves the path claim even if a matrix loses rank. [Lifting a distance path](../../../../TetraStereo/Combinatorics/UniversalFlipLift.lean)

To detect a planar pose, split the sites into two nonempty classes. Set within-class distances to their upper bounds and across-class distances to their lower bounds. Ignore the complementary copy of each split. **A reversal is possible exactly when at least one of the seven anchored matrices fails positive definiteness**, given feasible opposite-sign endpoints.

For a realized table $s_{ij}=\|p_i-p_j\|^2$ and balanced weights $\sum_i w_i=0$ we have

$$
-\sum_{i,j} w_iw_j s_{ij}=2\left\|\sum_i w_i p_i\right\|^2
$$

The left side is defined for every table. Its minimum over a box occurs at the split given by the signs of the weights. Every nonzero balanced vector has both signs. Starting from a feasible table, follow the segment toward a failed corner. At the boundary of strict positivity the form is positive semidefinite and singular. That boundary table supplies the flat pose. The failed corner itself can be impossible. The implementation tests three leading minors, since the determinant alone does not check all directions.

All seven tests are indispensable within this family. For each chosen split, use $[4,6]$ across the split. Within each part use $[6,8]$ for a balanced split or $[10,12]$ for a singleton split. Exactly the selected corner fails. In fact for any finite number of labels there are symmetric hollow boxes of width two off the diagonal with a **single singular table anywhere in the box**, at any prescribed nontrivial cut. This last statement concerns positivity on the balanced subspace. It gives no fixed three-dimensional embedding theorem for larger tables.

[Sign-cut reduction](../../../../TetraStereo/Combinatorics/UniversalFlipCut.lean) · [Uniqueness proof](../../../../TetraStereo/Combinatorics/UniversalFlipCutUnique.lean) · [Seven integer witnesses](../../../../TetraStereo/Combinatorics/UniversalFlipRuntimeCuts.lean) · [Endpoint decision](../../../../TetraStereo/Combinatorics/UniversalFlipRuntime.lean) · [Empty-box control](../../../../TetraStereo/Combinatorics/UniversalFlipRuntimeExamples.lean)

## When a four-ring stays embedded

Put all four squared sides in $[l,L]$ and the squared diagonals in $[u,U]$ and $[v,W]$. If both lower bounds exceed $L-l$, **every allowed ring is embedded** in the segment model. The closed opposite segments are disjoint and adjacent supporting lines meet only at their common endpoint. For feasible endpoints with opposite signs, motion exists exactly when $U+W\ge4l$. Planarity forces the two diagonals to cross in their interiors in this regime. Their squared lengths must sum to at least $4l$. A centered rhombus attains the feasibility threshold. [Planar criterion](../../../../TetraStereo/Combinatorics/UniversalFlipPlaneBox.lean) · [Embedded motion](../../../../TetraStereo/Combinatorics/UniversalFlipPlaneEmbedded.lean)

With a common floor $d=u=v$, $0<l\le L$, $0\le d\le2L$ and $U,W\ge d$, the **minimum squared gap over all allowed poses and points on opposite bonds** is

$$
\begin{cases}
0 & d\le L-l,\\
(d-L+l)/2 & L-l<d\le L+l,\\
\max\{l,(d-L)^2/L\} & L+l<d\le2L.
\end{cases}
$$

Equality examples include a disphenoid with nearest midpoints and an isosceles trapezoid with nearest endpoints. Both diagonals can be fixed exactly to $d$ in each example. Thus the common-floor condition $d>L-l$ is sharp. This minimum over poses is distinct from optimizing clearance along a particular motion. [Minimum and embedding equivalence](../../../../TetraStereo/Combinatorics/UniversalFlipPlaneEmbeddedLeast.lean)

### A scale check using cyclobutane

The [NIST CCCBDB entry for neutral cyclobutane](https://cccbdb.nist.gov/exp2x.asp?casno=287230&charge=0) lists a C–C distance of 1.555 Å. Use that number as the exact model edge $r$. Choose a puckered square with alternating heights $\pm8r/65$ and horizontal half-width $63r/130$. The 16–63–65 ratio is a chosen rational geometry. NIST supplies only the distance used here.

At fixed edges, the least common squared-diagonal ceiling allowing inversion is $2r^2=4.83605$ Å². The corresponding length is about 2.19910 Å, up from 2.13144 Å at the endpoints. Alternatively, keep the diagonals fixed and allow edges to shorten. The largest possible minimum edge length is $63r/65$. These are geometric tolerances. The calculation includes no hydrogens, vibrational averaging, energy model or experimental inversion barrier. [Scale theorem and rational replay](../../../../TetraStereo/Combinatorics/UniversalFlipScale.lean)

## From a local sign to a network

Begin with four distinct labels. In a finite sequence of steps, choose three labels from one earlier tetrahedron and add a new tip to that face. This allows branching and several tetrahedra on the same face. A label denotes the same point everywhere it occurs.

Use a nonempty set $R$ of poses satisfying two conditions.

1. Every triangle used for attachment stays noncollinear throughout $R$. Other faces may collapse.
2. Take any two poses in $R$ and interpolate all their local squared distances with the same parameter. **Every** pose with those interpolated local distances belongs to $R$. Independent closed bounds on the local distances, together with the face condition, have this property. Some coupled bounds also have it.

**A path between feasible endpoints exists if and only if each tetrahedron that changes strict sign has a globally feasible flat pose.** For each reversing cell $e$ one must find a whole-network pose $w_e\in R$ with $V_e(w_e)=0$. Different cells can use different poses. The criterion neither requires one pose where all the cells flatten nor forbids several from flattening together.

Necessity follows from continuity of signed volume. To prove sufficiency, first consider endpoints with no opposite strict signs. Lift the segment of distance tables on the root. At each attachment carry the next tip along in coordinates based on the moving shared face. Noncollinearity makes this frame continuous. A second application of this construction at fixed distances lets us choose the signs of all nonflat cells independently. At each flat witness choose the other signs to keep those already changed and those still to change. Join the resulting poses in sequence. Zero volume is compatible with either neighboring sign.

Let $k$ count the cells that are **never flat in any feasible pose**. The signs on those cells label the path components bijectively. There are exactly $2^k$ components. The count concerns labeled poses, with no identification of mirror images or permutations.

[Attachment rule](../../../../TetraStereo/Combinatorics/UniversalFlipTree.lean) · [Moving face](../../../../TetraStereo/Combinatorics/UniversalFlipLiftFace.lean) · [Sequence of reversals](../../../../TetraStereo/Combinatorics/UniversalFlipSchedule.lean) · [Network criterion](../../../../TetraStereo/Combinatorics/UniversalFlipNetwork.lean) · [Component count](../../../../TetraStereo/Combinatorics/UniversalFlipComponents.lean)

For local interval bounds the test can be phrased entirely in distances. Seek one symmetric, zero-diagonal table per cell, within its bands, agreeing on every shared pair. Each anchored Gram matrix must be positive semidefinite, with strictly positive face minor for each attachment. These conditions suffice for a common three-dimensional pose. For each reversing cell separately, add zero determinant for its matrix and ask for such a completion again. The proof gives an exact reduction. The cost table below does not cover this general coupled completion problem. [Completion theorem](../../../../TetraStereo/Combinatorics/UniversalFlipCompletion.lean)

### What changes at a single shared atom?

Suppose a piece with label set $J$ attaches to an existing system at no more than one site. The existing constraints depend only on the old labels, the attached constraints are translation invariant, and there are no further constraints between the pieces. Any two endpoint motions can then be combined by translating the moving piece to match the anchor. Conversely, a global path restricts to each piece. Finite component counts multiply.

In the formal representation the old system retains free coordinates for previously unused labels. There is an explicit homeomorphism from the attached space times $(J\to\mathbb R^3)$ to the product of the two original spaces. The extra vectors retain the relative translation and the old free coordinates. A single excluded-volume condition between the pieces can invalidate the hypotheses.

[Path test](../../../../TetraStereo/Combinatorics/UniversalFlipSpiro.lean) · [Product map](../../../../TetraStereo/Combinatorics/UniversalFlipSpiroHomeomorph.lean) · [Component formula](../../../../TetraStereo/Combinatorics/UniversalFlipSpiroCount.lean)

### Two tips that disagree about one shared edge

[Try the five-site experiment](shared-face.html). Take tetrahedra $ABCD$ and $ABCE$ on the same triangular face. For each tip $X$ impose

$$
AB^2=s\in[1,3],\qquad AC^2=BC^2=AX^2=BX^2=1,\qquad CX^2=k_X.
$$

There is no constraint on $DE$. Choose $k_D=1$ and $k_E=2$. Expanding the determinant gives

$$
V_X^2=s\,k_X(4-s-k_X)/4 .
$$

In isolation either tip can turn over. In combination, $D$ must reach $s=3$ to flatten, while the very existence of $E$ forces $s\le2$. The tip $E$ still turns over at $s=2$. All four strict sign pairs occur at $s=1$, **in exactly two components distinguished by the sign of $D$**. Keeping the same two tetrahedra and changing the parameters to equal values can remove that obstruction. Incidence alone misses the difference.

For any nonempty finite set of tips with $k_X>0$ and a common band $0<l\le s\le L$, a strict reversal requires $k_X=\max_Y k_Y$ and $4-k_X\in[l,L]$. For feasible endpoints these conditions on all reversing tips suffice. Tied maxima flatten together and their tips necessarily coincide at that event.

[Determinant](../../../../TetraStereo/Combinatorics/UniversalFlipFan.lean) · [Family theorem](../../../../TetraStereo/Combinatorics/UniversalFlipFanMotion.lean) · [All four sign patterns](../../../../TetraStereo/Combinatorics/UniversalFlipFanExample.lean) · [Rational replays](../../../../TetraStereo/Combinatorics/UniversalFlipFanRuntimeExamples.lean)

## What the other tips must see during a reversal

Write $A,B,C,X_i$ also for the position vectors. Apply the quadrilateral identity to $A,C,B,X_i$. Its four squared sides are all 1. The remaining term is an exact squared norm,

$$
\|A+B-C-X_i\|^2=4-s-k_i.
$$

If $X_j$ reverses, continuity forces a flat pose at $s=4-k_j$. At that instant $X_j=A+B-C$. Substitute in the same identity for every other tip to obtain

$$
\boxed{\qquad\|X_j-X_i\|^2=k_j-k_i\qquad\text{for every }i\text{ at once.}\qquad}
$$

This is a necessary condition even if additional contacts or ring closures constrain the motion. Restrict the admissible set in the [passage theorem](../../../../TetraStereo/Combinatorics/UniversalFlipFanPassage.lean) to the image of the proposed path. Any condition excluding that row of squared distances blocks the reversal. Attaining those distances alone does not guarantee passage under arbitrary additional restrictions.

### Distinct sites change the rule

Now impose injectivity on all labels, throughout the motion. Retain the positive parameters and common band above, with no other exclusions. Two results follow.

* **Existence.** A pose exists exactly when $l\le L$, $l\le4-k_i$ for every tip, no parameter occurs more than twice, and $l<4-k_i$ for every repeated value. This theorem allows even an infinite nonempty index set. Indeed, equal parameters leave at most two positions, distinguished by sign. A pair requires both positions. Conversely, choose $s=l$ and give each pair opposite signs. Distinct parameters already imply different distances from $C$.
* **Motion.** For a finite nonempty set of tips and two feasible injective endpoints, each strictly reversing tip must be the **unique** maximum of $k$, with $4-k_j\in[l,L]$. Those conditions suffice. In particular at most one tip can strictly reverse.

Necessity follows from the forced distances. For sufficiency, consider first a requested reversal at a unique maximum. No repeated parameter can be maximal, so no tied pair can flatten. For any such pair the product of signed volumes starts negative. A collision would make it nonnegative and force an intervening zero, which is impossible. Thus the unrestricted path preserves distinctness. If there is no strict reversal, first cap $s$ at the larger of its two endpoint values. Throughout this interval $s$ stays strictly below the flattening threshold of every repeated parameter. The unrestricted theorem still gives a path, and the same argument preserves distinctness.

**A controlled exchange.** Put $k_D=k_E=2$ and allow $1\le s\le3$. Start with opposite strict signs at $s=1$ and exchange the signs at the same $s$. Both endpoints have five distinct positions. Every exchange must pass through $s=2$ where $D=E=A+B-C$. The unrestricted test accepts and the distinct-site test rejects. The [geometric witness](../../../../TetraStereo/Combinatorics/UniversalFlipFanExchange.lean) and [arithmetic replay](../../../../TetraStereo/Combinatorics/UniversalFlipFanUniqueMeter.lean) check both sides of this example. The interactive illustration above uses the unequal parameters 1 and 2.

Distinct sites may approach arbitrarily closely across a family of inputs. The test prescribes no positive atomic radius, angle bounds or bond thickness.

[Forced position](../../../../TetraStereo/Combinatorics/UniversalFlipFanCollision.lean) · [Equal parameters](../../../../TetraStereo/Combinatorics/UniversalFlipFanFiber.lean) · [Existence](../../../../TetraStereo/Combinatorics/UniversalFlipFanExistence.lean) · [Preservation of distinctness](../../../../TetraStereo/Combinatorics/UniversalFlipFanPreserve.lean) · [Strict maximum theorem](../../../../TetraStereo/Combinatorics/UniversalFlipFanInjective.lean)

## What the executable tests decide

The Lean programs use a fixed arithmetic model. One word holds an exact rational of unbounded size. The counts include the listed arithmetic, comparisons, Boolean operations and control steps on supplied data and cyclic index lists. They exclude rational bit complexity, parsing, construction of coordinates and generation of a continuous path. None of the counts is a time in seconds.

| Test | Input and decision | Steps |
|---|---|---:|
| [selectM](../../../../TetraStereo/Combinatorics/UniversalFlipSelect.lean) | Ordinary side bands, existence of a closed polygon | $9N+5$ |
| [radialM](../../../../TetraStereo/Combinatorics/UniversalFlipRadialMeter.lean) | Ordinary side bands and one site's separation floors, existence and path connectedness | $18N+9$ |
| [cycleM](../../../../TetraStereo/Combinatorics/UniversalFlipCycleRuntime.lean) | Squared side bands and two rational poses, path existence | $32N+3$ |
| [lockedM](../../../../TetraStereo/Combinatorics/UniversalFlipRuntimeLocked.lean) | Six squared distance intervals, seven cuts for a known feasible four-site box | $386$ |
| [motionM](../../../../TetraStereo/Combinatorics/UniversalFlipRuntime.lean) | Same box and two rational poses, endpoint checks and path existence | $618$ |
| [runM](../../../../TetraStereo/Combinatorics/UniversalFlipFanRuntime.lean) | A complete list of $m$ tips, positive parameters, common band with positive lower bound and correct sign codes for feasible endpoints | $12m+14$ |
| [uniqueM](../../../../TetraStereo/Combinatorics/UniversalFlipFanUniqueMeter.lean) | Same fan data, injective endpoints and a list without repetitions, distinct sites throughout | $16m+16$ |

The first three tests check positive and ordered side bounds. Invalid bounds return `none`. For a valid cycle with side constraints alone, a negative motion answer means an endpoint failed its bounds. For four sites `motionM` returns `none` if either endpoint is outside the box. Its `some false` certifies two valid endpoints in different components. Both fan tests assume their input guarantees, including the sign codes and endpoint feasibility. Their costs omit checking those guarantees.

### Two fourteen-site controls

* [Coordinate replay](../../../../TetraStereo/Combinatorics/UniversalFlipCycleReplay.lean). Use the existing fourteen-carbon backbone in its unscaled units. Every squared side length, including the closing edge, is 3. Central inversion takes the signed volume on labels $(2,3,4,5)$ from $-4$ to $+4$. The side-only test accepts the path in 451 steps. It also accepts a deliberate collapse onto two alternating points. Lean proves the collapsed endpoint violates injectivity even with an empty list of additional stereochemical constraints. Changing just the closing requirement to 2 rejects the endpoints. Setting it to zero gives invalid input.
* [Separation replay](../../../../TetraStereo/Combinatorics/UniversalFlipRadialMeter.lean). In a separate model take all sides to be 1.54 Å and require each separation from zero to reach $1.54\min(i,14-i)$ Å. The decision takes 261 steps. Raising the floor at label 7 from 10.78 to 10.7801 Å changes acceptance to rejection. Equality forces two straight arcs retracing one another. A second test allows upper side lengths $(10,1,1,1)$ and lower lengths all 1. The floors $(0,3,2,1)$ pass. Raising the third entry to 2.001 fails.

## Application to larger systems

Any path in the full geometric constraint language restricts to a path on a chosen four-site subset. The [projection theorem](../../../../TetraStereo/Combinatorics/UniversalFlipRestriction.lean) uses six named closed bond or nonbond bands in the stated pair order, converts their units, and checks rational endpoint restrictions. Rejection rules out a motion of the whole system, regardless of the rest of the ring graph. Passing all such screens alone carries no global guarantee. The two-tip example shows why a pose of a single cell can fail to extend.

The broader project has a separate semialgebraic decision framework for specified constraints. Its scope differs from the low-cost special cases above. Full physical realizability would require justified models of nonbonded encounters, bonding, energetics and the conditions of observation. Even a correct geometric path need not be chemically accessible. No experimental validation of a path, naming authority decision, or general bit-complexity bound follows here.

## Relation to prior mathematics

The distance-to-Gram transformation has a classical history. [Laurent (1998)](https://www.sciencedirect.com/science/article/pii/S0024379597837147) develops the relation between the two matrix completion problems using Schoenberg's transformation. The seven cuts are related to sign tests for interval matrices such as [Rohn (1994)](https://doi.org/10.1137/S0895479891219216). Here a single squared distance can enter several entries of the anchored Gram matrix. Working with balanced weights keeps those dependencies intact.

[Sitharam and Gao (2010)](https://doi.org/10.1007/s00454-009-9160-8) study convexity and connectedness of Cayley configuration spaces, where additional distances serve as parameters. The distinction between a path of distances and a path between two prescribed coordinate realizations is central here. For spatial polygon spaces, bending motions and their singularities, see [Hausmann and Knutson](https://arxiv.org/abs/dg-ga/9602012) and [Bouloc](https://arxiv.org/abs/1505.04748). The proofs above work with labeled Cartesian assignments and explicitly include singular cases under the given hypotheses. These comparisons establish context. Historical priority remains unassessed.

## Verification record

The [focused entry point](../../../../TetraStereo/Combinatorics/UniversalFlipResults.lean) contains 103 kernel-only assertions. Its selected dependency closure comprises 173 project modules, including 99 in this series. The final integration run reused 169 cached modules. The reproduction package includes the plan, build log, source files, checksums, toolchain pin and bounded build instructions. The interactive illustration is independent of the proof checker.
