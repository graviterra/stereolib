# When three dimensions determine a missing distance

[Geometry studies](../) · [Download the ZIP](../../packages/universal-choice.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalChoiceResults.lean)

TetraStereo research note · 15 December 2026

[Lean entry point](../../../../TetraStereo/Combinatorics/UniversalChoiceResults.lean) · [Witness and replay tool](../../../../tools/ring_algebraic_witness.py) · [Reproduction package](replay.md)

## The finding

Twelve squared distances on six sites force a thirteenth to equal 2 in three dimensions. The same twelve readings allow **every value in $(0,4]$** for that squared distance in four dimensions, even with distinct sites. A proof system that treats arbitrary Euclidean dimension as interchangeable with three dimensions must miss the constraint.

There is a second distinction even within three dimensions. Suppose every measured square can be wrong by at most $\varepsilon$. Which multipliers $K$ guarantee an error of at most $K\varepsilon$ in the missing square, uniformly for sufficiently small errors? The answer is **exactly $K>11$**. The infimum is 11. Every positive tolerance window contains a counterexample to the multiplier 11.

These are theorems about an explicit metric framework. We also give a certificate criterion for arbitrary dimension, a separate stability calculation on the adamantane graph and an algorithm that returns exact witnesses and counts shapes for arbitrary finite ring constraints in a specified model. Historical priority is unassessed.

## 1. The six-site test

Write $UV^2$ for $\|U-V\|^2$. Label the sites $O,Z,A,B,C,D$ in that order. The twelve readings are

| Pairs | Nominal square |
|---|---:|
| OZ, OA, OB, OC, OD | 1 |
| ZA, ZB, ZC, ZD, AB, BC, AD | 2 |

The target is $CD^2$. Two other pairs, AC and BD, are unmeasured. The measured graph contains the six-cycle $O,C,B,A,D,Z,O$. The edges are distance readings. No chemical bond order, valence or atom type is implied.

**Exact geometry.** Set $O=0$. The first three vectors $Z,A,B$ form an orthonormal frame. In three dimensions $C$ is perpendicular to $Z,B$, and $D$ to $Z,A$. Thus $C$ lies on the A axis and $D$ on the B axis. Both are unit vectors. The missing square is 2 even before imposing distinctness. With distinctness, $C=-A$ and $D=-B$.

In four dimensions choose $Z=e_1,A=e_2,B=e_3,C=e_4$ and

$$
D=-\sqrt{1-t^2}\,e_3+t e_4,\qquad -1\le t<1.
$$

All six sites are distinct, the measurements are unchanged and $CD^2=2-2t$. Conversely, two distinct unit vectors have squared separation in $(0,4]$. This proves both endpoints of the [dimension comparison](../../../../TetraStereo/Combinatorics/UniversalChoiceDimension.lean).

### Sharp first-order sensitivity

Let $E(\varepsilon)$ be the supremum of $|CD^2-2|$ over injective 3D placements with all twelve absolute errors at most $\varepsilon$. For $0<\varepsilon\le 1/100$ the [upper estimate](../../../../TetraStereo/Combinatorics/UniversalChoiceDimensionSharp.lean) and [explicit lower construction](../../../../TetraStereo/Combinatorics/UniversalChoiceDimensionSharpWitness.lean) give

$$
11\varepsilon+\varepsilon^2
\ \le\ E(\varepsilon)\ \le\
11\varepsilon+54\varepsilon^2.
$$

For the upper estimate, translate $O$ to zero. Each recorded perpendicular pair has dot product of absolute value at most $3\varepsilon/2$ by polarization. The nearly orthonormal basis $Z,A,B$ remains independent. Express $C$ in this basis with coefficient vector $v$ and put $M=\sum_i |v_i|$. The three Gram rows each recover the corresponding coefficient within $(3/2)\varepsilon M$. The $Z$ and $B$ readings against $C$ have absolute value at most $3\varepsilon/2$, and $|A\cdot C|\le 1+\varepsilon$. Therefore

$$
(1-9\varepsilon/2)M\le 1+4\varepsilon,\qquad M\le 1+9\varepsilon.
$$

The B coefficient obeys $|v_B|\le(3/2)(1+M)\varepsilon$. Bound the unobserved $|B\cdot D|$ by $1+\varepsilon$. The three terms of $C\cdot D$ then give

$$
|C\cdot D|\le \tfrac32\varepsilon(M-|v_B|)+(1+\varepsilon)|v_B|
\le \tfrac32\varepsilon M+|v_B|\le (\tfrac32+3M)\varepsilon .
$$

This [dot bound](../../../../TetraStereo/Combinatorics/UniversalChoiceDimensionBound.lean) gives $|CD^2-2|\le (5+6M)\varepsilon$.

For the lower construction let $Z$ have length $\sqrt{1-\varepsilon}$. In the plane perpendicular to $Z$, place the projections of $D,A,B,C$ successively on the circle of squared radius $R=1+\varepsilon-\varepsilon^2/4$. The dot between consecutive projections is $T/2$ where $T=3\varepsilon+\varepsilon^2/2$. After the first two, each new projected point is $T/R$ times its predecessor minus the point before that. Assign axial coordinates alternating between $\varepsilon/2$ and $-\varepsilon/2$. The radial squares are $1+\varepsilon$, the three observed rim squares are $2-\varepsilon$, and the four pole-to-rim squares are $2\pm\varepsilon\sqrt{1-\varepsilon}$. The recurrence yields

$$
CD^2-2=11\varepsilon+2\varepsilon^2-\frac{T^3}{R^2}
\ \ge\ 11\varepsilon+\varepsilon^2.
$$

The nonzero excess is the reason the infimum fails. For $K>11$, choosing a window no larger than $\min(1/100,(K-11)/54)$ works. The estimates do not settle the sharp second-order term.

**What the program proves.** For any rational polynomial domain $F$, signed deviation expressions $e_i$ and target deviation $y$, the [rate compiler](../../../../TetraStereo/Combinatorics/UniversalChoiceRate.lean) tests

$$
K\ge0,\quad \exists\rho>0\quad \forall\,0\le\varepsilon<\rho\quad
\forall x\in F,\quad
\left(\forall i,\ |e_i(x)|\le\varepsilon\right)
\Rightarrow |y(x)|\le K\varepsilon.
$$

It distinguishes no finite multiplier, a closed ray and an open ray. In the last two cases it returns an algebraic root code for the endpoint. The [compiled six-site result](../../../../TetraStereo/Combinatorics/UniversalChoiceProbeSharp.lean) states that the metered program returns the open endpoint 11. This follows from its specification and the geometric proof. No large elimination run was timed.

## 2. When a dimension-independent proof exists

Let $a$ be a realized table of measured squared distances and $b$ the corresponding **signed** target square. Use sign $s=1$ for an upper prediction or $s=-1$ for the lower side, with $b$ signed accordingly. A placement gives a pair $(d,t)$ consisting of the measured squares and $t=s\,CD^2$. Include all placements, allowing coincidences and imposing no further predicates. Fix $K\ge0$.

The following conditions are equivalent.

1. In some positive neighbourhood of $a$ in measurement space, every placement of $n$ labels in $\mathbb R^{n-1}$ satisfies $t\le b+K\|d-a\|_\infty$.
2. There are real weights satisfying $\sum_i w_i a_i=b$, $\sum_i|w_i|\le K$ and, for **every scalar assignment** $x$ to the sites,

$$
s(x_C-x_D)^2\le\sum_i w_i(x_{u_i}-x_{v_i})^2 .
$$

3. The same error bound holds globally in every real inner product space.

**Proof.** In arbitrary dimension the measured and target data form a convex cone. Each coordinate contributes a scalar row, concatenation adds rows, and scaling the placement by $\sqrt{\lambda}$ scales every reading by $\lambda$. Translation and an orthonormal basis compress any placement of $n$ labels to at most $n-1$ coordinates. Thus condition 1 applies to the full cone near the realized reference. Interpolating from the reference towards any violation would give violations arbitrarily close to the reference.

Separate the cone from the open convex set $t>b+K\|d-a\|_\infty$. The target coefficient has strict sign because the reference is feasible and any upward shift there is forbidden. Normalize the separator as $w\cdot d-t$. The reference, its double and zero force zero offset and equality at the reference. Comparing the separating plane with the open set in both directions gives the dual norm bound. Testing the cone on one coordinate gives condition 2. Summing over coordinates and applying the norm bound proves condition 3. Restriction gives condition 1.

The [separation argument](../../../../TetraStereo/Combinatorics/UniversalChoiceDual.lean), [coordinate compression](../../../../TetraStereo/Combinatorics/UniversalChoiceDualCoordinatesBound.lean) and [equivalence](../../../../TetraStereo/Combinatorics/UniversalChoiceDualCriterion.lean) are machine checked. For rational inputs the [search](../../../../TetraStereo/Combinatorics/UniversalChoiceDualSearch.lean) returns jointly verified real algebraic coefficients or excludes all real coefficients. A finite budget is supplied. The equivalence assumes the nominal pair occurs together.

The [same twelve observations](../../../../TetraStereo/Combinatorics/UniversalChoiceProbeDual.lean) defeat every upper certificate at target 2. The 4D placement with target 4 already has zero measurement error. This explains precisely why a negative certificate search cannot rule out a useful three-dimensional theorem.

## 3. From one witness to all ring families

The [mixed model](../../../../TetraStereo/Combinatorics/UniversalStereo.lean) has one 3D point per label, all distinct, with rational constraints on lengths, nonbond distances, dot products, bend cosines, oriented determinants, selected alkene ligands and disjoint closed segments. Cycles can intersect arbitrarily. No ring basis enters the solver. Full finite label lists are required. Alkene priorities and the pairs of segments to check are supplied by the caller.

* **One joint point.** Project onto the next coordinate. For a scalar formula take the product of its nonzero cut polynomials and multiply by the coordinate variable. Roots cover the cuts. Rolle's theorem supplies a derivative root in each bounded gap, and shifts of the extreme roots cover the outer intervals. Exact tests select a feasible root. Pin it before projecting the next coordinate. Each step preserves a completion of the entire remaining problem. The [joint extractor](../../../../TetraStereo/Combinatorics/UniversalChoiceProgram.lean) returns a rational polynomial in ascending coefficient order and a zero-based distinct real-root index per coordinate. The [enclosure procedure](../../../../TetraStereo/Combinatorics/UniversalChoiceBox.lean) gives nested rational intervals of width $2^{-k}$.
* **One record per path component.** Sample every nonempty piece of a finite preconnected cover. The existing path compiler tests connection within the original feasible set. Remove duplicate components by testing whether their sets of reachable points intersect. The [resulting list](../../../../TetraStereo/Combinatorics/UniversalChoiceCount.lean) is in bijection with the path classes, including for unbounded or nonclosed sets. Its records give exact representatives. The existence of a path does not output a parametrized trajectory.
* **Shape within a component.** Search for a second point reachable from the first where a squared pair distance changes. If found, every intermediate value occurs. If every distance stays fixed across the component, each signed volume has constant square by the Gram identity and constant sign wherever nonzero by continuity. Thus every pose in that component is properly congruent. Two properly congruent poses always lie in the same component for the mixed model, by a continuous proper rotation and translation. Testing the endpoints of an arbitrary path alone would miss the possibility of changing distance along the path.
* **The count.** Every rigid component contributes exactly one labelled shape. A moving component contributes continuum many. The [metered count](../../../../TetraStereo/Combinatorics/UniversalChoiceCostSurvey.lean) uses a separate output for the continuum, with zero reserved for an impossible system. A moving component still has continuum many distinct **sets** of squared distances after discarding multiplicities. Each such set is finite, and their union covers a nondegenerate interval. This gives [continuum many classes even after arbitrary relabelling and reflections](../../../../TetraStereo/Combinatorics/UniversalChoiceRelabelOrbit.lean). In the finite case the labelled count is an upper bound for that further quotient.

The optional carbon and hydrogen [graph model](../../../../TetraStereo/Combinatorics/UniversalChoiceStereo.lean) has a separate exact witness theorem. It assumes unit carbon bonds, squared neighbour spans of $8/3$, specified hands and nonintersection of disjoint edges. The [optional shell](../../../../TetraStereo/Combinatorics/UniversalShellModel.lean) imposes four tetrahedral rays and model-specific contact thresholds. Its auxiliary shell slots are ordered. A count of paths in that expanded coordinate space could distinguish different names for identical hydrogen sites. No physical count of unlabelled hydrogen arrangements is inferred here.

## 4. A cage with uncertain measurements

On the once-subdivided tetrahedron, write $x_i$ for the four bridgeheads centered at their mean, and $y_{ij}$ for the six secondary sites in the same frame. The earlier [centered stress identity](../../../../TetraStereo/Combinatorics/HexagonStress.lean) and [exact cage work](../../../../TetraStereo/Combinatorics/ContactAdamantane.lean) are predecessors. In these coordinates

$$
4\sum_{\rm bonds}d^2-\sum_{\rm two\ steps}d^2
=2\sum_{i<j}\|y_{ij}-x_i-x_j\|^2
+\sum_i\left\|\sum_{j\ne i}(y_{ij}-x_i)+x_i\right\|^2 .
$$

With twelve unit bonds and eighteen incident dot products $-1/3$, the left side vanishes. The six site expressions follow. Under squared bond errors at most $\delta$ and **unnormalized** dot errors at most $\eta$, the stress is at most $12\delta+36\eta$. The new [metric completion bounds](../../../../TetraStereo/Combinatorics/UniversalChoiceAdam.lean) are linear in those tolerances in every real inner product space.

| Pair type | Count | Nominal square | Allowed deviation |
|---|---:|---:|---|
| Two steps apart | 18 | $8/3$ | $\pm(2\delta+2\eta)$ |
| Bridgehead and nonincident secondary | 12 | $11/3$ | $[-12\delta-33\eta,6\delta+15\eta]$ |
| Opposite secondaries | 3 | $16/3$ | $[-22\delta-66\eta,10\delta+30\eta]$ |

A direct estimate on positions would introduce square roots. Instead, on each triangular face form the three sums of pairs of unknown squares. Their remainders are squares of residual differences. Inverting the three sums retains the linear error scale. A second such identity for opposite pairs covers the last three entries.

The [ten-site control](../../../../TetraStereo/Combinatorics/UniversalChoiceAdamControl.lean) uses length bounds $[0.99,1.01]$ and dot tolerances $0.01$. These give $\delta=0.0201$ and $\eta=0.01$. The upper error $6\delta+15\eta=0.2706$ is below $1/3$. The 30 rows admit an explicit 3D placement. Adding the requirement that the distance between sites 0 and 7 be at least 2 makes the 31 rows inconsistent. These are normalized mathematical tolerances.

For general graphs a [rational stress checker](../../../../TetraStereo/Combinatorics/UniversalChoiceStress.lean) verifies a positive sum of outer products for a signed distance matrix in Laplacian form. A zero measured sum forces every row to vanish. The [positive pivot theorem](../../../../TetraStereo/Combinatorics/UniversalChoiceStressEliminate.lean) reconstructs a site as an affine combination excluding itself. An independent [three-anchor rule](../../../../TetraStereo/Combinatorics/UniversalChoiceReflectionRule.lean) recovers a distinct second point with the same three distances as a known first point, when the anchor triangle is noncollinear and the data are realized.

## 5. Evidence and scope

Sampling connected components is a longstanding problem in real algebraic geometry. See [Basu's survey](https://arxiv.org/abs/1409.1534). The use of stress to distinguish rigidity in a fixed dimension from rigidity in every dimension belongs to the framework literature, including [Connelly and Gortler](https://arxiv.org/abs/1401.7029). For quantitative bounds on nearby frameworks, see [Holmes-Cerfon, Theran and Gortler](https://arxiv.org/abs/1908.03802). The claims here concern these explicit examples, stated equivalences and their formal implementations. A priority review would be separate.

The focused Lean target used 281 project modules, including 78 in this development. The target passed with 386 kernel-authority assertions, including repeated checks at entry points, and 15 executable guards. The cost results are for the declared arithmetic RAM programs with exact words and constant-time label access. They do not bound arbitrary-precision bit costs or certify the independent Python implementation.

The independent Python replay checked 27 positive algebraic witnesses and repeated 17 solver refutations. It covers all 20 cases of the earlier `UniversalPlaneReplay.lean` as separate inputs. It also covers an ideal adamantane graph, a 72-site tetrahelix and five six-site controls. The tetrahelix has 210 edges and cycle rank 139. It is a geometric stress test with interior degree six. The Python six-site perturbations choose pole squares $2\pm\varepsilon$, a different feasible family within the same tolerance windows as the Lean construction. The strict tests at $10^{-2},10^{-3},10^{-4}$ all exceed the proposed bound $11\varepsilon$. The proofs cover a continuum of errors.

A positive Python report is checked by rational arithmetic, distinct-root counting and algebraic sign bounds against the original request. Negative reports repeat the solver with the same acceleration. They do not carry independent proofs of infeasibility. The algebraic sign checker and the solver translation remain outside the Lean proof. No project-wide clean build, chemical energy calculation, experimental validation or external nomenclature approval is claimed.

A physical interpretation requires a justified assignment of local geometry, allowed fluctuations, priorities, contact rules and the timescale for interconversion. This work decides and classifies the declared real constraints. It leaves open the map from arbitrary chemistry to a faithful constraint system.
