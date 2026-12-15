# When can a ring change shape?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-energy.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalEnergyResults.lean)

*Research note · TetraStereo · 15 December 2026*

[Interactive four-ring](clearance.html) · [Lean results](../../../../TetraStereo/Combinatorics/UniversalEnergyResults.lean) · [Reproduction archive](replay.md) · [Numerical data](c14-energy.json) · [Earlier geometry results](../geometry/)

**Main result.** Fix a rational polynomial description of the allowed configurations and an energy built from the operations specified below. Let $H(x,y)$ be the infimum of energy ceilings permitting continuous motion from $x$ to $y$. If any ceiling permits motion, exactly one of the following holds.

* $H(x,y)=\max(E(x),E(y))$.
* $H(x,y)$ is strictly larger and belongs to **one computable finite set of real algebraic numbers for the entire model**.

The endpoints may have arbitrary real coordinates. The set in the second case is exact. Every value in it comes from at least one pair. A separate test distinguishes an attained minimum from an unattained infimum. These statements include open, unbounded and mixed-boundary feasible sets. There is no bound on how many rings can share atoms.

The proof eliminates a continuous-path condition, leaving a Boolean formula in polynomial comparisons. This makes it possible to eliminate the endpoints too. We give the argument below, an independent compact-set algorithm, and an empirical control on the interpretation of energy. In the control, two force fields rank the same two cyclotetradecane conformations in opposite orders even when each field scores exactly the same coordinates.

The results concern model feasibility and motion. They give neither a calibrated electronic energy nor a rate constant. The input supplies the constraints, including any ligand priorities. A proof about those constraints cannot decide by itself which ones describe a molecule.

[Try the four-membered ring](clearance.html). At the displayed ceiling of 4.25, change **Allow equality** to **Strict** and then select **Strict + 0.01**.

## A four-membered ring with an exact answer

Fix $A=(-1,0,0)$, $B=(0,1,0)$, $C=(1,0,0)$. Close the four-cycle $A,B,C,D,A$ with edge lengths $\sqrt 2$, restricting the second coordinate of $D$ to be nonpositive. The two remaining sphere equations force $D=(0,y,z)$, $y^2+z^2=1$. The opposite edges stay disjoint. Assign the dimensionless angular energy

$$
 E(D)=(5\langle B-A,D-A\rangle-2)^2=(5y+3)^2.
$$

At $y=-3/5,\ z=\pm4/5$, both endpoint energies are zero. The ordered determinants are $+8/5$ and $-8/5$ when traversed from negative to positive $z$. Every continuous reversal hits $z=0$, forcing $y=-1$ and energy **4**. Conversely interpolate $z$ linearly between the endpoints and take $y=-\sqrt{1-z^2}$. This motion stays at or below 4. At the threshold itself the two sides do meet. A strict inequality would change the answer.

The [spatial reconstruction](../../../../TetraStereo/Combinatorics/UniversalEnergyHinge.lean) proves both directions, including recovery of the two coordinates from the three-dimensional problem. The [model proof](../../../../TetraStereo/Combinatorics/UniversalEnergyHingeModel.lean) also verifies a rational separating slab below the threshold. The [executable comparison](../../../../TetraStereo/Combinatorics/UniversalEnergyReplay.lean) has exactly the general procedure's verdict at **every rational ceiling**. The example illustrates how to certify a motion with a compulsory flat intermediate. No calibration to cyclobutane is implied.

## What the solver decides

Take a complete list of scalar names, a Boolean combination $D$ of rational polynomial comparisons, and a potential $E$ built using rational polynomials, arithmetic, natural powers, division and principal square roots. Define

$$
 K_t=\{x\mid D(x),\ E(x)\text{ is defined},\ E(x)\le t\}.
$$

A zero denominator or negative radicand excludes the placement. The [gate graph](../../../../TetraStereo/Combinatorics/UniversalPotentialFinite.lean) gives each admissible assignment exactly one auxiliary extension. Independent placements have independent gate values. Distance and path statements refer to the original coordinates. The [pair example](../../../../TetraStereo/Combinatorics/UniversalPotentialPair.lean) includes a harmonic spring and a 12–6 term with a common equilibrium length.

## Change a single contact rule

Place a point $P=(0,-2-d,0)$ next to the four-cycle, require $d\ge0$ and add $d^2$ to the energy. The point starts and ends at $d=0$. Only its separation from the moving vertex $D$ is constrained. At the endpoints the squared separation is $13/5$. At the compulsory flat crossing the distance is $1+d$.

| Required distance from $D$ to $P$ | Motion of $P$ | Exact set of permissible ceilings |
|---|---|---|
| At least 1 | Fixed | $[4,\infty)$ |
| Greater than 1 | Fixed | Empty |
| Greater than 1 | Movable | $(4,\infty)$ |

For required clearance $1+r$, $r\ge0$, the exact rule with a movable point is

$$
 (1+r)^2\le13/5 \quad\text{and}\quad a\ge4+r^2.
$$

Strict clearance makes **both** inequalities strict, even though the energy constraint itself remains weak. Necessity follows from the endpoints and the crossing. For sufficiency follow the original arc and set $d=r|5y+3|/2$. Then $d^2=r^2 E(D)/4$, and the squared separation equals $(1+d)^2+(4+2d)(1+y)$. The endpoint bound ensures this is at least $(1+r)^2$ throughout. When both inequalities are strict, increase $r$ slightly before applying the weak construction.

At $r=1/2$ the threshold is $17/4$. The replays include equality and differences of $10^{-6}$ on both sides. At $r=0.62$ even a ceiling of one million fails because the endpoints themselves violate clearance. [Displacement proof](../../../../TetraStereo/Combinatorics/UniversalCellHingeFrontier.lean) · [Cartesian equivalence](../../../../TetraStereo/Combinatorics/UniversalCellHingeCartesian.lean) · [Three outcomes](../../../../TetraStereo/Combinatorics/UniversalCellHinge.lean) · [Two-parameter theorem and tests](../../../../TetraStereo/Combinatorics/UniversalCellHingeSymbolic.lean)

## How to eliminate a path condition

For a Boolean combination $F(z,b)$ of rational polynomial tests, write $K_b=\{z:F(z,b)\}$. The moving coordinates are $z$. The tuple $b$ is held fixed along a path. The [motion compiler](../../../../TetraStereo/Combinatorics/UniversalCellMotion.lean) returns a quantifier-free formula $G(b)$ with

$$
 G(b)\quad\Longleftrightarrow\quad
 \exists\,\gamma:[0,1]\to K_b\text{ continuous},\
 \gamma(0)=x(b),\ \gamma(1)=y(b).
$$

The endpoints can be polynomial expressions in $b$. Taking independent coordinate names as parameters permits arbitrary real endpoints. A dummy parameter suffices if there are no free quantities. Since $G$ has the same syntax as the input, it can participate in another path test or be quantified by the ordinary scalar solver.

1. **Take one vertical coordinate $t$.** For each polynomial comparison list the derivatives of its difference in descending order down to the difference itself. Enumerate sign sequences, retaining zero. Each complete sequence determines the original truth value. For one target sequence project its joint realization with $F$ to the base by scalar quantifier elimination. Recursively cover that projection by connected pieces. At zero moving coordinates a fibre is empty or a point. [Derivative construction](../../../../TetraStereo/Combinatorics/UniversalCellTower.lean) · [Recursive cover](../../../../TetraStereo/Combinatorics/UniversalCellCover.lean)
2. **Lift only the chosen sequence.** Every point in the projected piece already has a witness for every prefix. Starting from the real line, the next polynomial is constant or strictly monotone on each surviving vertical interval because the derivative sign is known. The fibres remain nonempty intervals, uniformly open or uniformly singletons. They vary lower semicontinuously. Any open test interval meeting a fibre still meets nearby fibres. For equality at a strictly monotone root, choose nearby points on either side with opposite signs. Both signs persist locally, so the intermediate value theorem gives a nearby root. A constant or singleton fibre needs no root argument. This handles degree drops without tracking root identities. [Refinement](../../../../TetraStereo/Combinatorics/UniversalCellTopologyRefine.lean) · [Lifting theorem](../../../../TetraStereo/Combinatorics/UniversalCellLift.lean)
3. **Connect the pieces.** Lower semicontinuity makes the projection open relative to its base. A separation upstairs would separate the connected base, since an interval cannot straddle both sides. Join two pieces $A,B$ exactly when $A\cap\overline B\ne\varnothing$ or $B\cap\overline A\ne\varnothing$. Intersecting their closures alone would incorrectly join $(-1,0)$ to $(0,1)$. Each edge gives a connected union. Conversely a graph component is relatively closed and open in the covered set, since closure commutes with finite unions. The graph therefore captures the connected components exactly. [Graph proof](../../../../TetraStereo/Combinatorics/UniversalCellGraphCover.lean) · [Symbolic tests](../../../../TetraStereo/Combinatorics/UniversalCellGraphEdge.lean)
4. **Pass from connectedness to paths.** A separate proof below gives local path connectedness for every such set, with no closedness assumption. Thus graph membership is precisely existence of a path, including when a lower-dimensional piece is the only way through. [Combined theorem](../../../../TetraStereo/Combinatorics/UniversalEnergyConnectivity.lean)

For rational endpoints the [ring interface](../../../../TetraStereo/Combinatorics/UniversalCellRings.lean) returns all real ceilings as a formula. It needs neither a translation anchor nor energy invariance. The [fixed-ceiling evaluator](../../../../TetraStereo/Combinatorics/UniversalCellDirect.lean) shares the graph table, and the [catalogue interface](../../../../TetraStereo/Combinatorics/UniversalCellRingLandscape.lean) takes the constraints and potential without any endpoints.

## Why finitely many barrier heights suffice

For a monotone family $K_t$, call $m$ a strict merger if two points are already present together at some level $q<m$, cannot be joined at any level below $m$, and can be joined at every level above $m$. Neither outcome at $m$ is assumed.

* Fix $q$. Replacing either point by any other member of its path component at $q$ leaves all higher-level tests unchanged. There are only finitely many such components. More precisely, among points already present in $n$ classes, there are at most $n-1$ distinct later merger heights for $n>0$. Identify points joined at every level strictly above a proposed height. Each successive merger strictly reduces the number of classes. Classes born later fall outside this bound. [Count proof](../../../../TetraStereo/Combinatorics/UniversalCellMergesCount.lean) · [Sharper bound](../../../../TetraStereo/Combinatorics/UniversalCellMergesSharp.lean)
* Every strict merger has a rational $q$ witnessing prior admission. Taking the countable union makes the entire set of heights countable. Independently, the compiler lets us quantify over the two endpoints, a prior level, and all trial levels. One rational formula in $m$ describes exactly that set. [Elimination](../../../../TetraStereo/Combinatorics/UniversalCellMergesFormula.lean)
* On the line, truth is locally constant away from roots of nonzero atomic differences. If a countable set contained such a point, it would contain an interval. Hence all accepted heights are roots of one computable nonzero polynomial, with degree bounded by the sum of the atomic degrees. The Boolean formula filters out any extra roots. [Finiteness](../../../../TetraStereo/Combinatorics/UniversalCellMerges.lean)
* For energy sublevels, prior admission is precisely strict excess over both endpoint energies. If this fails and the pair can communicate, the infimum is the larger endpoint energy. Endpoints with arbitrary real coordinates can have nonalgebraic energies, which explains the exception. [Dichotomy](../../../../TetraStereo/Combinatorics/UniversalCellLandscape.lean)

A separate consequence concerns directed energy rises $H(x,y)-E(x)$. For unrestricted starts these differences need not form a finite set. For **two relative local minima** in the same model they do, even on a continuum of minimizing points. Local minimum values are countable by a countable-basis argument. They are definable because a minimum of value $a$ exists exactly when $K_a$ contains a point outside the closure of the strict sublevel. They too form a finite algebraic set. Taking differences with the possible heights proves the assertion. [Minimum values](../../../../TetraStereo/Combinatorics/UniversalCellMinima.lean) · [Finite rises](../../../../TetraStereo/Combinatorics/UniversalCellRises.lean)

This is related to the basin connectivity of [Becker and Karplus (1997)](https://aiichironakano.github.io/cs653/Becker-DisconGraph-JCP97.pdf#page=1), the finiteness theory of [Hardt (1980)](https://doi.org/10.2307/2374240), and the computation of persistence barcodes for polynomial filtrations by [Basu and Karisani](https://epubs.siam.org/doi/full/10.1137/22M1494415). Our result concerns path connectivity and the exact inclusion of the limiting height, including when the feasible set has missing boundary points. We make no claim to first discovery of these finiteness phenomena or to computation of higher homology.

## An independent solver on compact sets

For rational $t$ and rational endpoints $x,y$, [`checkPathM`](../../../../TetraStereo/Combinatorics/UniversalEnergyChecked.lean) checks closedness and boundedness over the reals. On compact $K_t$ it returns `some true` exactly when there exists a continuous $\gamma:[0,1]\to K_t$ with the two specified endpoints. An inadmissible endpoint returns `some false` on that domain. A failed compactness test yields `none`. Taking the potential identically zero includes arbitrary compact sets presented by rational polynomial comparisons. The implementation decides existence. It does not output a parametrized path in general.

For labelled molecules, [`Rings.pathM`](../../../../TetraStereo/Combinatorics/UniversalEnergyRingsPath.lean) compiles shared coordinates, distinct atom positions and the supplied bond, nonbond, dot, bend, oriented volume, alkene and segment tests. There is no bound on cycle rank in the theorem. Only the requested interactions are checked. An invariant model has a translation freedom which would make any nonempty unpinned sublevel unbounded. [Pin one atom](../../../../TetraStereo/Combinatorics/UniversalEnergyRingsAnchor.lean) by subtracting its position at each instant. Add back the linearly interpolated endpoint translations to recover a path between the original placements. This equivalence requires the stated invariance of the domain and energy on admissible geometries. It works even at collinear configurations. Compactness of the pinned slice is checked separately. Strict collision exclusions can leave a nonclosed slice.

## Why finite steps can decide a continuous question

Write $K=K_t$ and use the maximum absolute coordinate difference for distance. Say a ball about $c\in K$ is good when $w\mapsto d(c,w)$ has no positive local minimum on $K$ with value smaller than its radius.

1. **There is a good ball at every centre.** A local minimum value is the minimum on a member of a countable relative basis. Thus the set of distinct values is countable, even when a continuum of points minimizes the function. Quantifier elimination gives a formula for the values in the single free radius coordinate with the centre fixed. Polynomial signs are eventually constant to the right of zero. An interval of positive minimum values would be uncountable. The formula must therefore be false near zero. See the [one-variable proof](../../../../TetraStereo/Combinatorics/UniversalEnergyTame.lean) and [minimum test](../../../../TetraStereo/Combinatorics/UniversalEnergyScaleMin.lean).
2. **The feasible part of a good ball is connected for compact $K$.** If a point were separated from the centre, take a smaller closed ball still containing that point. Its compact intersection with $K$ splits into two disjoint compact pieces separating the pair. The piece missing the centre has a nearest point. This minimum is positive and lies strictly inside the smaller ball, so it is a local minimum on $K$. That contradicts goodness. [Descent proof](../../../../TetraStereo/Combinatorics/UniversalEnergyDescent.lean)
3. **Find a common scale.** Compactness supplies a positive $\varepsilon$ such that any feasible pair with distance less than $2\varepsilon$ belongs to some common good ball. This is a quantified test over all pairs. Search $\varepsilon=1,1/2,1/3,\ldots$ until it passes. The ball may depend on the pair. At this scale a walk cannot jump between components. [Scale search](../../../../TetraStereo/Combinatorics/UniversalEnergyScale.lean)
4. **Find a finite length.** Let $N$ be the maximum number of points in $K$ mutually separated by at least $2\varepsilon$. Compactness bounds $N$, so test successive packing sizes until the first failure. Every two points in a connected component admit a walk of at most $N$ links of length strictly less than $2\varepsilon$. Shorter walks can repeat the last vertex. Test the resulting finite conjunction over real intermediate coordinates. [Packing](../../../../TetraStereo/Combinatorics/UniversalEnergyPacking.lean) · [Walk bound](../../../../TetraStereo/Combinatorics/UniversalEnergyPackingReach.lean)
5. **Recover a continuous motion.** Small connected neighborhoods allow successively finer chains with summable displacement and vanishing local oscillation. Their limit is continuous and stays in the closed set. The straight chords of the finite walk need not be feasible. [Limit construction](../../../../TetraStereo/Combinatorics/UniversalEnergyArc.lean)

The bound in step 4 is sharp. If an endpoint is still unreachable after $N$ steps, consider the successive relative open sets reached after one, two, up to $N$ steps inside its component. Boundary points between the stages, together with the initial point, would give $N+1$ mutually separated points. For a positive integer $N$ at $\varepsilon=1$, the [real interval $[0,2N-1]$](../../../../TetraStereo/Combinatorics/UniversalEnergyPackingExact.lean) has packing number $N$ and needs $N$ links. In the [discrete row](../../../../TetraStereo/Combinatorics/UniversalEnergySharp.lean) of integers in the same interval the open unit neighborhoods connect, but the centres need $2N-1$ links. This second example concerns motion in a thickened set. Its original points are isolated.

A negative verdict for feasible endpoints also admits a finite independent form. Cover one compact piece with interiors of rational boxes and keep the other strictly exterior to each box. Check universally that every feasible point is in one of those two open regions. A point lying only on an uncovered face invalidates the certificate. [Box construction](../../../../TetraStereo/Combinatorics/UniversalEnergyBoxes.lean) · [Certificate checker](../../../../TetraStereo/Combinatorics/UniversalEnergyFence.lean)

The underlying connectivity question has a substantial history. Canny's [1988 roadmap construction](https://doi.org/10.1016/0004-3702%2888%2990055-0) and the subsequent [general semialgebraic roadmap algorithm](https://academic.oup.com/comjnl/article-abstract/36/5/504/392577) address configuration-space connectivity. The feature studied here is the Lean-checked route through local minima, an automatically verified scale and a sharp packing bound. Historical novelty and competitive complexity have not been established.

## From compact pieces to arbitrary constraints

For compact fibres a uniform component bound follows by separating any finite number of components with clopen pieces. For a generic centre the minima of squared distance on those pieces are distinct. Each gives a local minimum value on the full fibre. Their number is bounded by the sum of the degrees in the value variable after eliminating the witness and its neighborhood. The centre and all parameters, including the energy ceiling, remain free. [Choice of centre](../../../../TetraStereo/Combinatorics/UniversalEnergyComponentCountCentre.lean) · [Bound](../../../../TetraStereo/Combinatorics/UniversalEnergyComponentCountFibre.lean)

For general formulas push negations to the atoms, impose a box of size $n$ and strengthen each strict inequality to have margin at least $1/(n+1)$. This gives increasing compact stages. Any finite selection of representatives of different path components occurs in a common stage. Two such representatives cannot merge there. Treating the stage bounds as real parameters therefore bounds the number of path components of the union. This argument uses only finitely many points. A whole path need not fit in a single such stage. [Compact stages](../../../../TetraStereo/Combinatorics/UniversalEnergyComponentCountStages.lean) · [Path classes](../../../../TetraStereo/Combinatorics/UniversalEnergyPathClasses.lean)

Apply this result also to intersections with every open ball. At an accumulation point choose successively smaller nested path components that still accumulate there, possible by finiteness at each step. Connect successive choices inside the shrinking balls on successive dyadic time intervals. The radii control continuity at the limiting time. This proves continuous access even from an excluded limiting point, with only the initial instant allowed outside. If the centre is included, a different component accumulating there would now connect to it. Thus every path component in a relative ball about the centre contains a relative neighborhood of the centre. [Continuous access](../../../../TetraStereo/Combinatorics/UniversalEnergyAccessSelect.lean) · [Local path connectedness](../../../../TetraStereo/Combinatorics/UniversalEnergyAccess.lean)

For a locally closed set $K$ there is also a positive search by bounding coordinates and requiring distance at least $1/(n+1)$ from $\overline K\setminus K$. Every continuous path in $K$ fits at some stage by compactness of its image. Failure at a single stage cannot establish disconnection. The general sign construction above supplies a terminating decision without this search. [Clearance search](../../../../TetraStereo/Combinatorics/UniversalEnergyExhaustionCheck.lean)

## What a barrier certificate says

If there is a path within one compact upper sublevel then the infimum is attained. If the endpoints split at the infimum, a rational fence separates them there. Every path in the compact upper sublevel must meet the uncovered remainder. Its minimum energy would be a strictly greater lower bound. A minimizing path also reaches the threshold somewhere along its image. This proof allows real ceilings. [Minimax theorem](../../../../TetraStereo/Combinatorics/UniversalEnergyMinimax.lean)

With a valid lower bound and a feasible compact upper bound, $n$ bisections give a bracket of width $(u-l)/2^n$. The upper endpoint remains feasible. In the hinge model eight rounds narrow $[0,8]$ to $[127/32,4]$, using 33 steps with the specialized comparator. [Bisection](../../../../TetraStereo/Combinatorics/UniversalEnergyBisection.lean)

For rational endpoints, even without compactness, the symbolic computation gives one of three outcomes. The ceiling set is empty, a closed upper ray or an open upper ray. In the nonempty cases the output can record the infimum exactly as rational coefficients in increasing degree order and a zero-based index among **distinct real roots**. The [encoder](../../../../TetraStereo/Combinatorics/UniversalCellAlgebraicRank.lean) and [decoder](../../../../TetraStereo/Combinatorics/UniversalCellDecode.lean) recover the same point. Keep the inclusion flag alongside the root. The threshold alone loses the difference between the first and last rows of the four-ring example.

The [communication height](../../../../TetraStereo/Combinatorics/UniversalEnergyLandscape.lean) obeys $H(x,z)\le\max(H(x,y),H(y,z))$ under the stated common compact upper-level hypothesis. It is symmetric, with $H(x,x)=E(x)$. If two energies on the same domain differ by at most $\varepsilon$ after an additive shift on the union of their optimal sublevels, under the compact-path hypotheses their aligned heights differ by at most $\varepsilon$ and their rises relative to the start differ by at most $2\varepsilon$. Scores at a few points cannot establish this uniform hypothesis.

The [shape test](../../../../TetraStereo/Combinatorics/UniversalShape.lean) uses squared distances and signed volumes to compare configurations up to proper rigid motion. Given a noncollinear reference angle, three squared distances and one signed volume per atom suffice. Competitors need not be noncollinear. In the [local minimum test](../../../../TetraStereo/Combinatorics/UniversalShapeFourMinima.lean), the [shape-dependent preparation cost](../../../../TetraStereo/Combinatorics/UniversalEnergyRingsCost.lean) falls from $184n^3+78n^2+30n+46$ to $436n+42$, excluding common terms and the decision itself. A [wall certificate](../../../../TetraStereo/Combinatorics/UniversalEnergyRingsWall.lean) keeps admissibility separate from the target condition. On a closed admissible domain with the stated rigid invariance and a translation anchor, a successful wall test with nonnegative rise yields an actual target local minimum. A positive rim rise bounds every escape through that rim.

## A physical check on cyclotetradecane

The [earlier exact geometry](../../packages/universal-geometry.zip) supplies a centrosymmetric $C_{14}H_{28}$ placement from integer lattice coordinates. Its historical antecedent is [Dale, 1963, Fig. 1b](https://doi.org/10.1039/JR9630000093). For context see also [Dragojlovic's review of cycloalkane conformations](https://link.springer.com/content/pdf/10.1007%2Fs40828-015-0014-0.pdf#page=27). We tested whether the lattice placement survives relaxation and whether two models agree about its ordering relative to a competitor.

Using explicit hydrogens, the initial gradient norms were 93.90 and 216.48 kcal mol⁻¹ Å⁻¹ in MMFF94 and UFF. Both relaxed structures retained inversion symmetry to within $2\times10^{-12}$ Å. Their respective energy changes were 29.0945 to 6.0114 and 86.2682 to 25.2383 kcal/mol. The exact geometric input was far from stationary in either field.

We reused the same 256 independently generated starting geometries per field, 128 each from ETKDGv3 and randomized distance geometry. All 512 optimizations met the numerical convergence criterion. Two per field returned within 0.05 Å carbon RMSD of the relaxed reference. Four UFF runs scored lower and no MMFF94 run did. The best distinct competitor in both fields came from ETKDGv3 conformer 39. Cross-relaxation recovered the other field's competitor within $1.1\times10^{-7}$ Å. Alignments allow translations and proper rotations over the 28 carbon-cycle relabellings. The competitor and its mirror remained separated by 0.615 and 0.625 Å carbon RMSD respectively, which concerns static geometry only.

For all four relaxed frames the numerical Hessians had 120 positive internal curvatures after removing six rigid motions. Central differences of gradients at steps from $10^{-3}$ to $10^{-6}$ Å agreed on that sign count. Each of 24 local perturbations per field returned to the reference basin. These tests support local numerical stability. They do not establish global optimality or persistence of handedness.

**The reversal survives holding the coordinates fixed.** Each row scores the same two coordinate arrays in both fields without further optimization. Entries are competitor minus relaxed reference, in kcal/mol.

| Geometry optimized in | MMFF94 score difference | UFF score difference |
|---|---:|---:|
| MMFF94 | +2.976382 | −0.439829 |
| UFF | +3.108998 | −0.601603 |

The best additive shift of MMFF94 relative to UFF is the midpoint of the extreme score discrepancies. The smallest possible maximum error is half their range. On the two pairs separately these errors are 1.708106 and 1.855300 kcal/mol. Requiring a single shift over all four geometries also includes deformation costs. The optimal shift is 17.466178387054690 and the residual is 4.240589683053107 kcal/mol for the eight archived decimal scores. Lean verifies [the arithmetic](../../../../TetraStereo/Combinatorics/UniversalEnergyOffset.lean). The scores themselves are numerical RDKit outputs. This is a lower bound on model disagreement on any larger set containing these points. It gives no upper bound on barrier error and selects no experimentally preferred field.

[Experiment source](../../../../validation/ring-chronology/check_c14_energy.py) · [Coordinates, scores and diagnostics](c14-energy.json) · [RDKit embedding](https://www.rdkit.org/docs/source/rdkit.Chem.rdDistGeom.html) · [Force-field setup](https://www.rdkit.org/docs/source/rdkit.Chem.rdForceFieldHelpers.html) · [Gradients and minimization](https://rdkit.org/docs/source/rdkit.ForceField.rdForceField.html)

## Computation and limits

The [focused Lean entry point](../../../../TetraStereo/Combinatorics/UniversalEnergyResults.lean) checks the transitive axioms of 62 declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed by the [kernel authority check](../../../../TetraStereo/KernelOnly.lean). The focused dependency closure contains 239 project modules. There are 88 executable `#guard` checks across the 148 energy, potential, shape and cell modules. Some modules were reused from the existing cache. Those tests complement the universal proofs.

**What ran.** Small [motion queries](../../../../TetraStereo/Combinatorics/UniversalCellMotionReplay.lean) include a zero-dimensional raw run, a half-line cover with nine labels, a one-dimensional motion and a parameter-controlled gate. The last two skip a redundant singleton self-loop by a proved equivalence. The [direct ring evaluator](../../../../TetraStereo/Combinatorics/UniversalCellDirect.lean) was exercised with no atoms, including negative, zero and positive ceilings. [One-variable elimination](../../../../TetraStereo/Combinatorics/UniversalCellIntervalReplay.lean) certified a proposed peak of one on $[1,2]$ for $1-(z^2-2)^2$, whose maximum occurs at $\sqrt2$. The [rank tests](../../../../TetraStereo/Combinatorics/UniversalCellAlgebraicMeterReplay.lean) ran full encoding of a linear singleton and specialized rational probes for quadratics. Ring examples use proven specializations. Full generic graph construction and all-pairs elimination on a nontrivial molecule have not been demonstrated.

**Why the time limit mattered.** An initial 35-second check of the compact solver was inconclusive. A 1,200-second allowance and an 8 GiB aggregate memory limit with swap disabled exposed a memory failure after 148.679 seconds. Even with no free coordinates, two occurrences of the same constant energy created separate equalities. The walk test spent the resources after the packing checks. [Splitting conjunctions and substituting equality pivots](../../../../TetraStereo/Combinatorics/UniversalEnergyJoinWalk.lean) preserved the verdict. The revised probe under the same limits finished in 10.160 seconds including the focused build, with a systemd-reported peak of 541.2 M. The [regression tests](../../../../TetraStereo/Combinatorics/UniversalEnergyTrial.lean) use 23,133 arithmetic RAM steps on the true case and 5,858 on the false case. This is a small diagnostic with a warm cache. It cannot predict performance on a ring.

During development of the independent sign-based compiler a separate zero-dimensional gate case approached its memory limit, and a direct ring test with a zero polynomial and no atoms exhausted a 4 GiB scope. The latter now avoids auxiliary gates for a plain polynomial. Both tests pass with the corresponding shortcuts. Raw symbolic rank construction for quadratics also proved costly.

**Cost model.** A word holds a label, a reference, a counter or an exact rational. The [meter](../../../../TetraStereo/Combinatorics/HexagonRuntimeMeter.lean) charges local operations, controls and traversals under the specified evaluation strategy. It gives neither a bit-complexity bound nor a retained-memory bound. It does not measure Lean compilation, parsing or RDKit. The [cover recurrence](../../../../TetraStereo/Combinatorics/UniversalCellCoverMeter.lean) includes failed sign profiles. A vertical list of length $d$ generates $3^d$ words. The simple description $0\le x\land x\le1$ already gives 81 labels before pruning. Repeated expansion of a shared formula can cost far more than its construction.

After the endpoint vectors and adjacency matrix are available, [symbolic propagation](../../../../TetraStereo/Combinatorics/UniversalCellGraphMeter.lean) adds $4k^3+5k^2+7k+10$ steps for $k$ labels under reference sharing. With rational input the [Boolean version](../../../../TetraStereo/Combinatorics/UniversalCellBool.lean) evaluates each entry once and adds $2k^3+3k^2+5k+8$ steps after entry construction and evaluation. The [all-pairs work](../../../../TetraStereo/Combinatorics/UniversalCellLandscapeMeter.lean) includes the later eliminations on expanded syntax. The exact root [encoding](../../../../TetraStereo/Combinatorics/UniversalCellAlgebraicMeter.lean) and [decoding](../../../../TetraStereo/Combinatorics/UniversalCellDecode.lean) have separate recurrences. The cost of constructing adjacency tests remains a practical limitation.

## Reproduction

The [archive](replay.md) contains the focused source closure, build rules, environment pins, proof plans, logs, example, input geometry, numerical script and checksums. Use the archive README for the bounded Lean procedure. For the numerical run we used Python 3.12.15, NumPy 2.5.5 and RDKit 2025.09.6. Run the following commands from the root of the extracted energy ZIP.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B \
  validation/ring-chronology/check_c14_energy.py --out tmp/c14-energy-replay.json
cmp tmp/c14-energy-replay.json output/six-vertex-manuscript/universal-energy/c14-energy.json
```

The second local run reproduced the JSON byte for byte. Floating-point last digits, embedding outcomes and optimization convergence can vary across builds and platforms. The mathematical results depend only on the supplied model. The numerical experiment is separate evidence about the choice of model.
