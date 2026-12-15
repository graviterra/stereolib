# When can we remove a bridge atom?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-hinges.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalHingeResults.lean)

Nine unit-arm bridges permit unit separation between six junctions at a sharp cosine error of about 0.028472. This clearance condition applies to the junctions. The next study also includes the bridge atoms.

**Companion notes**

- [Nine almost equal distances in three dimensions](six-junctions.md)

**Exact reduction of spatial ring constraints** · TetraStereo research note · 15 December 2026

[Six-junction clearance law](six-junctions.md) · [Interactive figure](bridge-clearance.html) · [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalHingeResults.lean) · [Reproduction package](replay.md)

A two-bond path fixes a possible range of distances between its ends. In a cage many such paths meet. Solving each independently loses the requirement that **one set of junction coordinates must realize all their distances**. Conversely, solving for every atom at once can introduce many unnecessary variables. The question is when a common junction solution already guarantees a drawing of all the actual bonds.

## Exact angles with arbitrary junction topology

Replace any finite list of pairs of labelled junctions by private two-bond paths. The two bonds of one path have the same prescribed length $r$. This value can vary between paths. The bridge bend has an arbitrary rational cosine interval, including a singleton. Junctions are distinct, each pair has distinct ends, and every occurrence gets its own internal site. Parallel requests are allowed.

**Fixed-position theorem.** Keep every junction where it is. For each path with base length $d$ check
\[
 0<d<2r,\qquad 1-\frac{d^2}{2r^2}\in B.
\]
These conditions are necessary and sufficient for a simultaneous drawing. All sites are distinct, all incident bonds with different opposite ends bend, nonincident segments are disjoint, and no third site lies on the supporting line of a bond. No geometric regularity of the junctions is required. The segments connecting the original pairs are virtual. They can cross.

The reason is that an individual bridge can rotate on a circle. To avoid the line of an old bar or the plane through a pole and a disjoint bar, exclude a finite list of planes. A plane which cuts a circle properly removes at most two positions. A plane through a terminal cannot contain this whole circle since the circle plane is the perpendicular bisector of a nonzero span. The invariant requires noncollinearity of triples containing an **actual bar**. Thus three old collinear junctions pose no problem. [Construction](../../../../TetraStereo/Combinatorics/UniversalHingeFixed.lean) · [Conversion of cosine windows](../../../../TetraStereo/Combinatorics/UniversalHingeAngle.lean) · [Equivalence with the full drawing](../../../../TetraStereo/Combinatorics/UniversalHingeClosed.lean)

An additional [open-set theorem](../../../../TetraStereo/Combinatorics/UniversalHingeDense.lean) allows strict conditions coupling *all* the private sites. If some choice of points on the circles satisfies an open condition, a crossing-free choice satisfies it too. This includes strict separation and nonzero orientation inequalities. In this version the coupled condition still has to be solved. The theorem supplies no license to drop a contact or replace a strict inequality by a weak one.

### What a common angle does

For a uniform cosine $k\in(-1,1)$ and unit arms, every base has length $\sqrt{2(1-k)}$. Rescale the junctions by the reciprocal of this length. The problem is exactly injective unit-distance placement in three dimensions with unrestricted nonedges. Conversely rescale back and lift every bridge. Consequently **the set of possible junction graphs is identical at every fixed noncollinear angle** under these assumptions. [Lean proves this for rational cosines](../../../../TetraStereo/Combinatorics/UniversalHingeExact.lean). Additional absolute distance constraints break the scale invariance.

Two published results give useful zero-error decisions. [Frankl, Kupavskii and Swanepoel, Theorem 1](https://arxiv.org/pdf/1802.03092#page=2) give an injective unit-distance placement in dimension at most three for graphs of maximum degree at most three except those containing $K_{3,3}$. For maximum degree four the same theorem gives dimension at most four. [House](https://doi.org/10.1016/j.disc.2013.05.005) then excludes dimension four for graphs with at most nine edges apart from $K_{3,3}$. The [Python classifier](../../../../tools/ring_subdivision_audit.py) applies these results component by component after collapsing parallel requests for the adjacency test. It labels use of an external existence theorem. Those cases supply no coordinates. The external graph theorems are outside our Lean verification.

### How much flexibility removes an obstruction?

Measure error by $|\cos\theta+1/3|\le\delta$ at **each bridge**. The table concerns unit arms with no minimum clearance beyond distinctness. Each row gives the exact condition guaranteeing a solution for the named graph or every graph in a class. The Lean tolerance interface takes rational $\delta$. The single $K_5$ theorem takes real $\delta$.

| Junction graph | Condition | Reason the endpoint matters |
|---|---|---|
| [$K_{3,3}$](../../../../TetraStereo/Combinatorics/UniversalHingeToleranceBiclique.lean) | $\delta>0$ | Three common points on three equal spheres are impossible for distinct centers. |
| Every four-colorable graph | $\delta>0$ | A regular tetrahedron provides a prototype. A perturbation separates coincident color classes. |
| [$K_5$](../../../../TetraStereo/Combinatorics/UniversalHingeFiveCage.lean) | $\delta\ge20/57$ | A triangular bipyramid attains equality. |
| Every loopless multigraph of degree at most four | $\delta\ge20/57$ | Brooks' theorem reduces each component to four colors or a simple $K_5$. |
| [Every five-colorable graph](../../../../TetraStereo/Combinatorics/UniversalHingeToleranceFive.lean) | $\delta>20/57$ | Two copies per color in $K_{2,2,2,2,2}$ destroy the equality case. |

The degree-four application uses [Brooks' theorem](https://www.math.brown.edu/reschwar/M1230/brooks.pdf) externally. Components of maximum simple degree at most three use greedy four-coloring. A degree-four simple clique of order five has no room for parallel edges or other neighbors. Disconnected components can be placed far apart.

The five-site inequality $12\min d^2\le7\max d^2$ is the three-dimensional instance of [Schütte's theorem, stated by Swanepoel](https://arxiv.org/abs/1304.7033). Our [affine-dependence proof](../../../../TetraStereo/Combinatorics/UniversalHingeFive.lean) uses signed weights that sum to zero. Applying it to $8/3\pm2\delta$ forces $20/57\le\delta$. More information survives than this one number.

* [Equality rigidity](../../../../TetraStereo/Combinatorics/UniversalHingeFiveRigid.lean) forces a **unique** two-site class of poles and a three-site rim. The four within-class bridge cosines are $-13/19$ and the six other cosines are $1/57$. An independent exact quadratic-arithmetic witness checks 20 unit bonds, 40 incident pairs and 150 disjoint pairs of skew bonds.
* Choose one representative of each class of the five-partite graph. At equality replacing a pole by its twin leaves the other four sites fixed, so the three rim sites still form the rim. We now have three poles with a single common distance to the same three rim sites, contradicting the $K_{3,3}$ obstruction. Above equality, [a generic perturbation](../../../../TetraStereo/Combinatorics/UniversalHingeTolerance.lean) of five prototype points suffices.
* A separate [sum bound](../../../../TetraStereo/Combinatorics/UniversalHingeFiveSum.lean) holds for any affinely dependent family of $n\ge3$ sites with all squared separations at least $l$. The sum over ordered pairs is at least $[n(n-1)+2n/(n-2)]l$. For five points in space the factor is $70/3$. This concerns the sum, while Schütte's bound concerns the extremes.

## Longer paths and general pieces

A two-terminal expression combines positive length windows in series and parallel. Each series operation creates a private atom. Parallel operations share both terminals. Repeated direct measurements restrict the same segment. The classical planar linkage setting is studied by [Cruickshank and McLaughlin](https://arxiv.org/abs/0911.5293). Our test must additionally justify a spatial drawing of the actual bonds.

Parallel composition intersects intervals. If $[a,b]$ and $[c,d]$ denote valid interval limits with arbitrary inclusion flags, the series result is
\[
  (\max(0,a-d,c-b),\, b+d).
\]
[The open ends are exact](../../../../TetraStereo/Combinatorics/UniversalHingeBand.lean). If a series join is straight on a provisional drawing, its span may still be valid when a side is virtual. Slack in that side allows a strict triangle. Two actual adjacent bonds must bend.

In reconstruction, temporary edges stay in the working graph. Keep disjoint working edges skew and nonorthogonal. This prevents a forbidden plane from swallowing a later circle, including at a right angle between incident edges. With $b$ forbidden planes, [a search of $2b+1$ candidate positions](../../../../TetraStereo/Combinatorics/UniversalHingeCircleExact.lean) is complete. [The spatial proof](../../../../TetraStereo/Combinatorics/UniversalHingePlace.lean) lifts the scalar decision to an embedded drawing, with fixed endpoints. The nonorthogonality condition is a construction device for this recursion.

For **any graph of junctions**, replace each edge by such a piece with no direct terminal bond. Its accepted interval is open. The [assembly equivalence](../../../../TetraStereo/Combinatorics/UniversalHingeAssembly.lean) allows every additional open condition on the junctions. A prototype can even identify nonadjacent junctions. Interpolate a short distance toward distinct points of the cubic moment curve. All the required determinants and scalar products are polynomials in one parameter, nonzero at the curve end. They vanish at only finitely many parameters. [The generic placement](../../../../TetraStereo/Combinatorics/UniversalHingeGeneric.lean) supplies every temporary edge, so all pieces lift together.

For chains with at least $q\ge2$ bonds, normalize individual lengths into $[1,R]$. The [chain interval](../../../../TetraStereo/Combinatorics/UniversalHingeChainSolve.lean) is $(L,U)$ where $U$ is the sum of lengths and $L=\max(0,2\max_i l_i-U)$. If $R<2q-1$, all contain $t=(R+1)/2$. Four colors can use a regular tetrahedron of side $t$. In a simple five-site clique either all lower limits are below $2t/3$, allowing a bipyramid of diameter $t$, or one edge has room for the two opposite apices of two regular tetrahedra sharing a face. Their separation is $\sqrt{8/3}\,t<5t/3$. [The formal certificate](../../../../TetraStereo/Combinatorics/UniversalHingeSubdivision.lean) covers each of these cases and disjoint unions. Brooks' theorem gives the degree-four corollary. The Python implementation uses five vertices of an octahedron for the short case. The proofs and code share the interval test.

The ratio is sharp. Two parallel $q$-bond paths with one bond of length $2q-1$ and all remaining bonds of length one force a straight cycle. This is a worst-case guarantee. Larger ratios can be feasible on individual inputs.

## Decisions and independent checks

Let $m$ count measured leaves and $k$ count pieces. Costs refer to the [eager arithmetic RAM model](../../../../TetraStereo/Combinatorics/HexagonRuntimeMeter.lean). A rational word and a bounded local test have constant cost. These expressions exclude bit lengths and numerical coordinate construction.

| Lean decision | Work before or in place of general real elimination |
|---|---|
| [One series-parallel expression](../../../../TetraStereo/Combinatorics/UniversalHingeNet.lean) | $4m-1$ for the whole Boolean decision |
| [Indirect pieces](../../../../TetraStereo/Combinatorics/UniversalHingeMeter.lean) | $4m+k+4$ plus the reduced solver |
| [Equal-arm bridges](../../../../TetraStereo/Combinatorics/UniversalHingeDecide.lean) | $6k+4$ plus the reduced solver |
| [Six-junction clearance](../../../../TetraStereo/Combinatorics/UniversalHingeCutoff.lean) | One fixed rational template |

The [reduced solver](../../../../TetraStereo/Combinatorics/UniversalMeterStereo.lean) uses three coordinates per junction. Its real elimination term can dominate. A junction constraint named `bond` is a distance measurement. It creates no extra physical segment in this reduction. The [rational certificate completeness theorem](../../../../TetraStereo/Combinatorics/UniversalHingeRational.lean) applies to indirect pieces and open junction constraints. A certificate can require a small perturbation before assembly. Exact bridge angles have a different fixed-position lifting theorem and can require irrational junction coordinates.

The [edge tool](../../../../tools/ring_hinge_audit.py) peels degree-zero, degree-one and degree-two sites, inserting projected edges. It reports a residual core when elimination stops unless a separate obstruction decides the input. A certified $K_4$ minor [admits a choice of lengths](../../../../TetraStereo/Combinatorics/UniversalHingeMinor.lean) from a strict metric that remains impossible in any real inner product space at ±17% relative error. This is an existence statement about adversarial data. Even exact Euclidean distances can force a crossing, as the [rectangle with both diagonals](../../../../TetraStereo/Combinatorics/UniversalHingeMinorSquare.lean) demonstrates.

The replay covered all 32,768 simple graphs on six labels. Of these, 21,544 allowed complete peeling and 11,224 returned certified four-branch obstructions to that elimination order class. The 21,544 assigned-length checks used an independent shortest-detour calculation. A further 1,600 four-regular subdivision tests ranged from five to 199 junctions. The 1,024-junction example has 3,072 sites after subdivision. The Python graph procedures, their input conversion and coordinate illustrations are separately tested implementations.

Eleven saved carbohydrate frameworks passed the **free-length** check. Each full linear or branched twelve-residue example has 255 sites and 266 bonds. Across the four full inputs the first adversarial relative length errors that can spoil strict cycle closure lie between 0.6537 and 0.6564. The large margins reflect freedom to change angles and to move sites close together. They are unrelated to acceptable molecular strain. The cyclodextrin control uses stored scaled fractional triples in an auxiliary Euclidean metric.

## Scope

The exact criterion is a statement about finite specified drawings. The solved examples leave junction valence angles, nonbonded radii involving private atoms, chemical energy, conformer populations and CIP choices unspecified. A proposed inequality for the sum of outgoing junction vectors was discarded because it lost a transverse term. No junction-angle bound here depends on that proposal. The previous work on arithmetic tensor cuts motivated asking what a partial solution has to retain. The geometric proofs here use Euclidean distance and continuity directly. There is no claim of historical priority, complete IUPAC coverage or experimental realization.
