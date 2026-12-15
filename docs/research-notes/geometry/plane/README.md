# How many distances determine a ring system?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-plane.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalPlaneResults.lean)

Research note · TetraStereo · 15 December 2026

[Lean results](../../../../TetraStereo/Combinatorics/UniversalPlaneResults.lean) · [Ring replay](../../../../tools/ring_profile_audit.py) · [Distance graph generator](../../../../tools/ring_hub_audit.py) · [Reproduction archive](replay.md)

**Three noncollinear anchors turn distance completion into a connectivity problem if every site has a reading to every anchor.** The resulting graph has a vertex for each distinct off-plane profile. Exactly one binary choice survives in each connected component. The count is valid even for repeated profiles, coplanar sites and disconnected systems. One more exact distance can resolve at most one independent choice. The optimal strategy does equally well without adapting its queries to the answers.

A related construction shows why the coverage assumption matters. Give each of a collection of new sites just three distances to selected sites outside the anchor plane. A single such site can enforce a relation on three signs that no collection of parity equations can express. Replicating the construction encodes ordinary three-literal satisfiability using pair readings alone. When the three distances have a common squared target of $15/8$, the smallest uniform error that permits one global placement takes just three values.

## 1. The exact recovery law

Let $n$ labelled sites be distinct points in real three-space. Measure the complete squared-distance rows of a noncollinear triple $A,B,C$ and any additional pairs $E$. The counting results assume **at least one injective realization**. No other restrictions are imposed on its competitors. Section 4 addresses inconsistent inputs and extra predicates.

Put $A$ at the origin, $B$ on the positive first axis and $C$ in the upper half of the first two coordinate axes. With $D$ denoting squared distances, write

$$
\begin{aligned}
u&=D_{AB}, & x_i&=(D_{Ai}+u-D_{Bi})/(2u),\\
w&=D_{AC}-u x_C^2, & y_i&=((D_{AC}+D_{Ai}-D_{Ci})/2-u x_Cx_i)/w,\\
h_i&=D_{Ai}-u x_i^2-w y_i^2, &
p_i&=(x_i\sqrt u,y_i\sqrt w,s_i\sqrt{h_i}).
\end{aligned}
$$

Here $u,w>0$. The [normalization proof](../../../../TetraStereo/Combinatorics/UniversalPlaneGeometry.lean) uses a proper motion, so it preserves ordered hands. Every nonzero height carries one sign $s_i\in\{-1,1\}$. A zero height carries none.

Call $(x_i,y_i,h_i)$ a profile. Discard the zero heights and identify labels with the same profile. There can be at most two such labels per profile. If two occur they occupy opposite sides by injectivity. Join two profiles whenever an additional measured pair has one endpoint in each. Include isolated vertices and count connected components $c$. If every height vanishes, set $c=0$.

| Quantity | Exact value |
| --- | ---: |
| Labelled placements modulo translation and proper rotation | $2^c$ |
| Completed squared-distance tables | $2^{\max(c-1,0)}$ |
| Further pair readings necessary and sufficient for one table | $\max(c-1,0)$ |

**Proof.** Compare any candidate with a fixed realization. Reversing one member of a doubled profile requires reversing the other. For two nonflat labels, their squared distance is

$$
u(x_i-x_j)^2+w(y_i-y_j)^2+h_i+h_j-2s_i s_j\sqrt{h_ih_j}.
$$

The two possible values differ by $4\sqrt{h_i h_j}>0$. Hence each reading fixes the product of the two signs. Their changes relative to the reference must agree. Conversely a simultaneous reversal in any set of components preserves all observations and cannot introduce a collision. Distinct component words give different proper-motion classes since the ordered anchor triangle fixes the normalized frame. When $c>0$, reversing every component preserves all distances and exchanges the two hands of any nonflat site over the triangle. These are the only two possibilities per table. This proves the first two rows. See [component equivalence](../../../../TetraStereo/Combinatorics/UniversalPlaneComponents.lean) and [completion count](../../../../TetraStereo/Combinatorics/UniversalPlaneRecovery.lean).

A new pair is already determined exactly when it touches the plane or joins sites in the same component. Otherwise it joins two components and halves the number of remaining tables, for either possible answer. A star on one representative per component suffices. For the converse, follow any always-correct adaptive strategy on one true input. All completions matching its realized transcript follow the same branch. If fewer than $c-1$ edges were queried, at least two groups would remain. Reversing one gives the same transcript and a different table. The [isolation bound](../../../../TetraStereo/Combinatorics/UniversalPlaneQueries.lean) and [decision-tree theorem](../../../../TetraStereo/Combinatorics/UniversalPlaneAdaptive.lean) formalize both directions, including the zero-component case. The upper-bound tree uses a classical inverse on valid answers. It establishes query complexity. Section 4 gives a separate executable decision.

**What a ring contributes.** During feasibility checking a closing edge can expose a contradiction. Once feasibility is known, the closing edge of a cycle whose other edges already connect its endpoints consumes a reading without reducing ambiguity. An edge connecting different components does reduce it. This distinction uses the graph after removing flat sites and identifying repeated profiles. A count of chemical rings alone cannot recover it.

There is substantial prior work on these mechanisms. [Liberti, Masson, Lee, Lavor and Mucherino](https://arxiv.org/abs/1010.1834) prove a probability-one power-of-two result for discretizable molecular distance geometry. [Connelly and Whiteley](https://doi.org/10.1007/s00454-009-9220-0) relate generic global rigidity across dimensions by coning. Here every site uses the same anchor triangle. That hypothesis enables an exact formula including degeneracies and a sharp bound on every successful transcript. We make no historical priority claim.

## 2. Choosing the three anchors

Suppose the mandatory pairs are all bonds of a graph $G$. For a triple $A$, write $H=G-A$ for the induced graph on the remaining sites. Suppose $n\ge4$, the three anchors are the only sites in their plane, and no two other labels have the same profile. With $m_H$ edges and $c_H$ connected components, $H$ is now the profile graph. Three complete rows contain $3n-6$ distinct unordered pairs excluding diagonals. Exactly $m_H$ mandatory pairs lie outside those rows. The sharp total number of distinct pairs is therefore

$$
M(A)=3n-6+m_H+c_H-1=4n-10+\beta_1(H),
\qquad \beta_1(H)=m_H-(n-3)+c_H.
$$

**Minimizing the number of additional readings and minimizing the total number of readings can give different anchor choices.** The first objective minimizes $c_H$. The second minimizes the number of independent cycles left after deleting the anchors. Two connected residual graphs can have different costs.

If $G$ contains $k$ vertex-disjoint cycles, at least $\max(0,k-3)$ of them survive any triple deletion. They are independent since each cycle has an edge absent from every other one. This gives an anchor-independent lower bound of $4n-10+\max(0,k-3)$ whenever the geometric hypotheses hold for every triple. A design reaching the bound proves its own optimality. The greedy choice of anchors and the greedy packing of cycles need not be optimal in general.

## 3. What happened on the saved sugars

The [integer replay](../../../../tools/ring_profile_audit.py) reads only the rows, bond distances and additional star readings in its reconstruction step. It propagates signed height products along paths using $(z_i z_j)(z_j z_k)/h_j=z_i z_k$ for nonzero intermediate heights. It checks other paths for agreement. A separate verification compares every reconstructed pair with the stored triples.

All four 12-mer geometries agreed on the following counts. Indices start at zero. The two full and heavy subsets in each topology come from two stored coordinate sets.

| Labels | Anchor indices | Components | Tables before extra readings | Extra readings | Total distinct pairs |
| --- | --- | ---: | ---: | ---: | ---: |
| All 255 | 0, 1, 2 | 7 | 64 | 6 | 1,021 |
| All 255 | 133, 134, 135 | 1 | 1 | 0 | 1,022 |
| All 255 | 6, 17, 28 | 1 | 1 | 0 | **1,019** |
| Heavy 133 | 0, 1, 2 | 3 | 4 | 2 | 533 |
| Heavy 133 | 7, 8, 9 | 1 | 1 | 0 | 534 |
| Heavy 133 | 6, 17, 28 | 1 | 1 | 0 | **531** |

For the first triple on 255 labels, the star reads six distances from label 3 to labels 10, 11, 133, 134, 135 and 136. Choosing 6, 17 and 28 instead leaves one connected component and nine independent cycles. Each glucan has twelve vertex-disjoint cycles, proving the minimum of $4(255)-10+9=1{,}019$. The full table has 32,385 off-diagonal unordered pairs. All 266 mandatory bond pairs are included in the 1,019. The same calculation on the 133 heavy labels gives 531.

The host framework has 77 labels and seven disjoint cycles. The triple 0, 17, 23 attains the lower bound of 302 pairs. The six-site glucopyranose and five-site fructofuranose examples attain 14 and 10 respectively. **These are minima in the three-complete-row model with all bonds compulsory.** Unrestricted measurement design is a different problem.

In total, the audit reconstructed **29 designs on 11 inputs**, checking **502,759** unordered pairs with repeats across designs. The optional `--certify-design` pass covers 12,530,944 possible triples by proof. For each ordered-by-index pair of anchor candidates, it normalizes the integer plane normals obtained by adding each later label. A zero normal detects collinearity. A repeated unoriented normal detects a coplanar quadruple, taking its first two labels as the pair. Distinct entries in every distance row exclude duplicate profiles. The verifier exhibits disjoint cycles, computes the bound, and checks attainment. It does not solve 12,530,944 independent reconstruction problems.

The source-geometry checks take place **after** reconstruction. The decision tree has to work among all injective real competitors, including those with further degeneracies. Giving the tree prior knowledge that every competing structure satisfies the geometric checks could change the lower bound. The exact counts and query theorems are Lean results. The graph identity and packing bound above are written deductions. The files and the Python certificate are computational evidence.

### Provenance and limits

The synthetic linear and branched glucan coordinates are from the earlier all-views study, stored in units of $10^{-4}$ Å. The small rings use the Cartesian columns of [Cremer and Pople, Table I](https://s3.smu.edu/dedman/catco/publications/pdf/JACS_97_1354_1975.pdf#page=4) from the [Brown and Levy sucrose refinement](https://doi.org/10.1107/S0567740873003353). The host uses major positions from [Seidel and Koleva, β-cyclodextrin 10.41-hydrate](https://journals.iucr.org/e/issues/2009/12/00/tk2569/). For consistency with the saved fixture we used its fractional coordinates scaled by $10^7$ as Euclidean triples. Those squared distances do **not** represent the physical crystal metric. The archive contains all eleven exact inputs. The earlier export routine lives at `validation/ring-chronology/check_all_view_molecules.py` in the full checkout.

The reconstructed distances are derived from the same coordinates used for the final comparison. The replay tests what these partial data imply about the full table. It provides no new experimental observations or guarantee of stability under rounding.

## 4. An exact decision when the data might be inconsistent

The [new solver](../../../../TetraStereo/Combinatorics/UniversalPlaneSolve.lean) takes the previous partial rational table and [seven kinds of requests](../../../../TetraStereo/Combinatorics/UniversalStereo.lean). It accepts precisely when one injective placement realizes them all. The theorem `same_decision` identifies its output with the earlier solver. The theorem `solveM_five` also identifies it with [five-site tests using one common distance table and common orientation bits](../../../../TetraStereo/Combinatorics/UniversalAtlasFive.lean). Independently completing each five-site restriction would lose the shared choices.

1. Read a missing directed entry from its reverse, and a missing diagonal as zero. Preserve contradictory entries. Try the earlier rational reconstruction and its justified early exits.
2. If undecided, look for three complete rows giving $u,w>0$. The candidate coordinates are defined even on inconsistent rows. Check every supplied reading and every potential collision independently.
3. A pair test needs one square root. Tabulate its permissions for equal and opposite height signs. Bond and nonbond length intervals work the same way. Each permission either fails, imposes one parity, or imposes nothing. Contract the parity equations.
4. Search only the $k$ representatives still visible to dot, bend, hand, ordered alkene and segment requests. Each request concerns at most four labels. The [local decision](../../../../TetraStereo/Combinatorics/UniversalPlaneLocal.lean) therefore needs at most six square roots including the two shared base roots. The [sign arithmetic](../../../../TetraStereo/Combinatorics/UniversalPlaneRadical.lean) checks signs before squaring and admits zero, repeated and dependent radicals.
5. If no suitable triple exists and the first trial was inconclusive, retain the [general real decision](../../../../TetraStereo/Combinatorics/UniversalAtlasFallback.lean).

For $n$ labels and $m$ extra requests, a suitable triple and only length requests give the following upper bound in the [arithmetic meter](../../../../TetraStereo/Combinatorics/HexagonRuntimeMeter.lean).

$$
12n^3+1746n^2+12mn^2+36mn+224n+68m+72.
$$

In the general three-row case the [remaining search](../../../../TetraStereo/Combinatorics/UniversalPlaneResidualCost.lean) includes $2^k$ leaves. The fallback has a formula-dependent [elimination bound](../../../../TetraStereo/Combinatorics/UniversalMeterDecide.lean). The meter charges fixed-size rational templates and indexed lookups, scans lists eagerly and counts the selected control branches. These results do not bound arbitrary-precision bit growth, compiler work, parser costs, memory or wall time. The polynomial is an upper bound for this implementation. It is separate from the optimal number of oracle queries.

### An irrational missing entry

In the [five-site fixture](../../../../TetraStereo/Combinatorics/UniversalAtlasReal.lean) the last two points have the same projection and height magnitudes $1,\sqrt2$. Their missing squared distance is $3-2\sqrt2$ for like hands and $3+2\sqrt2$ for opposite hands. Neither value fits the previous rational full-table packet. The [20 executable cases](../../../../TetraStereo/Combinatorics/UniversalPlaneReplay.lean) accept each branch separately, reject exactly 3, and check the hands against the selected branch. Each case verifies the route, answer, residual rank and charge. A direct length constraint contracts the two heights before the hands are tested. The same inequality expressed as a dot request leaves both representatives visible.

## 5. How one unanchored site changes the problem

With three complete rows, adding more fully anchored labels and projecting away their signs still yields only parity relations. To see how this can fail, first allow one dot request. Let each Boolean variable have two labels at $(t,0,\pm1)$, with $t=2,3,\ldots$. Supply their distances to $(0,0,0),(1,0,0),(0,1,0)$. Each pair has identical profiles. Injectivity forces the negative literal to have the opposite sign to the positive literal.

For literals $x,y,z$, form the dot product at the complement of $y$, with endpoints $x,z$. Its vertical contribution is

$$
(s_x+s_y)(s_z+s_y)=
\begin{cases}
4 & \text{if all three signs agree},\\
0 & \text{otherwise}.
\end{cases}
$$

[Prescribing its planar contribution](../../../../TetraStereo/Combinatorics/UniversalPlaneNAE.lean) enforces the not-all-equal relation, abbreviated NAE. This relation has six allowed words, whereas the projection of a consistent system of parity equations has a power-of-two number of words. A dot product is a linear combination of three squared distances. Prescribing it does not amount to prescribing those three entries separately.

### A construction using individual distances only

Make three distinct occurrence sites for each clause, each with its own opposite label and anchor readings. Require each occurrence to match its source literal by prescribing their squared horizontal separation as the full squared distance. Now the three tips have coordinates

$$
(t-1,0,a),\quad(t,0,b),\quad(t+1,0,c),\qquad a,b,c\in\{-1,1\}.
$$

The centers $t$ for successive clauses differ by three. Add one site, the hub, with exactly three incident measurements, all to those tips. **It receives no anchor measurements.** Require all three squared lengths to be $41/16$.

| Pattern | Hub coordinates |
| --- | --- |
| Uniform | Impossible |
| $a=c\ne b$ | $(t,\pm1,a/4)$ |
| $a=b\ne c$ | $(t-1/2,\pm1/4,-b/2)$ |
| $a\ne b=c$ | $(t+1/2,\pm1/4,-b/2)$ |

Three distinct collinear tips have no equidistant point. For each remaining pattern, subtracting the three sphere equations in pairs fixes the first and third coordinates. Either sign of the second coordinate works. Different clauses use separated strips in the first coordinate. The second coordinate separates each hub from the core sites with that first coordinate. Thus every consistent assignment gives one common injective placement. The [global proof](../../../../TetraStereo/Combinatorics/UniversalPlaneAssembly.lean) also recovers a single assignment from any placement.

For $m$ NAE clauses at any exact squared leg length $d>5/2$, the [proper-motion count](../../../../TetraStereo/Combinatorics/UniversalPlaneMultiplicity.lean) is $2^m$ times the number of satisfying NAE assignments. With at least one variable the [table count](../../../../TetraStereo/Combinatorics/UniversalPlaneMultiplicityTables.lean) is half that. These counts retain labels, including those of the hubs.

### From ordinary satisfiability to five-site completion

Replace each ordinary disjunction $x\lor y\lor z$ by $\operatorname{NAE}(x,y,u)$ and $\operatorname{NAE}(\neg u,z,F)$ with fresh $u$ and a shared reference $F$. Set $F$ false and $u=\neg(x\lor y)$ in the forward direction. Decode original truth values relative to $F$ in the reverse direction. The [two-clause expansion](../../../../TetraStereo/Combinatorics/UniversalPlaneNAEThree.lean) preserves existence. Auxiliary assignments need not be unique.

From ordinary 3SAT with $n$ declared variables and $m$ clauses, the [measurement list](../../../../TetraStereo/Combinatorics/UniversalPlaneGraph.lean) uses $5+2n+16m$ sites and $15+6n+54m$ entries, including three diagonal zeros and both directions of anchor pairs. Scaling positions by four makes every squared reading a natural number bounded by $16((n+7m+2)^2+2)$. If feasible, there is an [integer witness](../../../../TetraStereo/Combinatorics/UniversalPlaneLattice.lean) with each coordinate bounded in magnitude by $4(n+7m+2)$. The [five-site theorem for these lists](../../../../TetraStereo/Combinatorics/UniversalPlaneFive.lean) identifies 3SAT with the existence of a common completion passing all the local tests.

The list can be written in polynomial time directly from the displayed indices and formulas, with variables renumbered consecutively. Together with [the complexity of 3SAT](https://www.cs.toronto.edu/~sacook/csc463h/notes/np_463.pdf#page=7), this gives NP-hardness for the indicated completion problem. The Lean statements establish the equivalence, sizes and numerical bounds. The inference in a bit-cost model is a written argument. The broader hardness of distance-graph embedding goes back to [Saxe](https://citeseerx.ist.psu.edu/document?doi=40c783985abafb4ea653373c0ffbfd76f27ab7a5&repid=rep1&type=pdf#page=5). See also [Liberti and colleagues' survey](https://arxiv.org/abs/1205.0349). The small integer witnesses apply to this construction. They give no general certificate-size bound for arbitrary real embeddings.

There is a concrete chemical limitation. In a clause $(x,x,\neg x)$ with one variable, the first two copied positive sites lie at horizontal coordinates 3 and 4 with the same height as the source at 2. The segment from the source to the second copy passes through the first copy. Such a measurement is legitimate here. Interpreting every listed pair as a physical bond would introduce extra restrictions.

## 6. A sharp transition with measurement error

Keep the core and all copies exact. Give **every hub leg** the same closed squared-distance interval $[l,h]$, with $l\le h$. Let $\delta=h-l$ and $v=\max(1-\delta,0)$. The [single-hub result](../../../../TetraStereo/Combinatorics/UniversalPlanePhase.lean) and the [simultaneous placement theorem](../../../../TetraStereo/Combinatorics/UniversalPlaneDichotomy.lean) give necessary and sufficient conditions.

| Signs of the tips | Permitted exactly when |
| --- | --- |
| All equal | $\delta\ge1$ and $h>1$ |
| Alternating | $h\ge25/16$ |
| Adjacent equal pair with the third different | $h\ge 2+v^2/2$ |

For uniform signs the mean squared distance to the endpoints is the middle squared distance plus one. The middle distance must be positive because the hub is distinct. This explains the strict inequality at $h=1$. For alternating signs a weighted sum of the squared distances with weights $5,6,5$ is 25 plus 16 times the squared distance to $(t,0,a/4)$. For unequal endpoint signs write the hub as $(t+X,Y,Z)$. The endpoints have mean squared distance $2+X^2+Y^2+Z^2$. Comparing each endpoint with the middle forces both $|X|$ and $|Z|$ to be at least $v/2$. The [inequalities](../../../../TetraStereo/Combinatorics/UniversalPlanePhaseBase.lean) are attained by choosing their signs according to the equal pair and filling any surplus squared radius in $Y$. At the limiting radius $Y$ can vanish, but then $|Z|<1$ still keeps the hub off both literal lines.

The exact NAE region is $\delta<1$ and $h\ge 2+v^2/2$. Everywhere else [two binary permissions per clause suffice](../../../../TetraStereo/Combinatorics/UniversalPlaneBinaryBase.lean). This is a classification for the specified incidence construction. The [rational interval solver](../../../../TetraStereo/Combinatorics/UniversalPlaneBandDecision.lean) handles reversed bounds as well. When $h<l$, feasibility requires zero clauses. Outside the NAE region, for ordered bounds and $n$ variables and $m$ indexed NAE clauses, the eager charge is exactly $3n+5m+13+2m(10n+28)$. The NAE branch uses a search over $2^n$ assignments. The meter assumes indexed access to the clauses. It excludes constructing or repeatedly traversing a linked-list 3SAT expansion.

### A three-valued optimization problem

Fix a squared target of $15/8$ and allow absolute error $e\ge0$ about that target on each hub leg. For $e<1/2$, the slack in the adjacent-pair inequality factors as

$$
15/8+e-2-(1-2e)^2/2=2(e-1/4)(5/4-e).
$$

At $e=1/4$ the first adjacent pattern becomes possible. At $e=1/2$ uniform patterns become possible too.

| Error | Global feasibility | Example attaining the left endpoint as its minimum |
| --- | --- | --- |
| $0\le e<1/4$ | Every triple must alternate, a parity test | $(x,\neg x,x)$ |
| $1/4\le e<1/2$ | Exactly NAE satisfiability | $(x,x,\neg x)$ |
| $e\ge1/2$ | Every sign assignment extends | $(x,x,x)$ |

Widening the interval only adds placements. The decision problem nevertheless passes from parity to a family containing 3SAT and then to unconditional acceptance. This describes the relations and reductions in the three regions. It does not prove a separation of complexity classes.

The [minimum theorem](../../../../TetraStereo/Combinatorics/UniversalPlaneWindow.lean) holds for any finite number of clauses and arbitrary repeated or negated literals. The [executable optimizer](../../../../TetraStereo/Combinatorics/UniversalPlaneMinimum.lean) returns the least real error as a rational, with a proved charge. It first tests zero by parity and only on failure tests NAE. For the expanded ordinary formula, the optimum is at most $1/4$ exactly when that formula is satisfiable.

### Verification and scope

The [boundary replay](../../../../TetraStereo/Combinatorics/UniversalPlaneBandReplay.lean) exercises all three minima, sharp endpoints, reversed bounds, empty inputs and an ordinary contradictory formula. Separately the [Python audit](../../../../tools/ring_hub_audit.py) exhausts 4,160 ordered one- and two-clause ordinary formulas on two declared variables. It checked the projection of all satisfying expanded words, built 12,768 witnesses for original satisfying assignments and checked 10,656 further layouts across 72 formulas using only the first variable. The unused second bit still contributes a factor of two. There were 3,134,592 individual measurement checks including repeats. The independent sphere search enumerates the scaled integer grid. Exhaustiveness over the reals follows from the proofs.

The combined focused target contains 141 named kernel checks. The executable replays and Python audits are separate evidence. The full solver allows arbitrary finite ring incidence within its supplied predicates. Ligand ordering, physical bond restrictions, the choice of distance bands, energy and experimental accessibility require their own justification. Neither the counting theorem nor the hardness construction supplies those chemical premises.
