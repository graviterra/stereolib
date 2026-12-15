# One geometry for every ring

[Geometry studies](../) · [Download the ZIP](../../packages/universal-geometry.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalResults.lean)

**Research note and verification guide · 14 December 2026**

[Lean entry point](../../../../TetraStereo/Combinatorics/UniversalResults.lean) · [Cyclotetradecane SDF](cyclotetradecane.sdf) · [Exact coordinates](cyclotetradecane.json) · [Source and replay archive](replay.md)

## What is decided

Every atom has one position. Every occurrence of an atom in a ring, a contact test or a stereochemical request refers to that same position. Suppose the local requests are finite Boolean combinations of polynomial sign conditions over real coordinates with rational constants. A common realization exists exactly when their conjunction survives elimination of all coordinates. This criterion works for arbitrary overlaps, including cyclic overlaps of any size. The pattern of intersections tells us **which variables to share**. It cannot by itself decide whether the shared values agree.

The implementation proves equivalence to an executable Boolean answer in Lean 4.28.0. Positions may be irrational. No coordinate bound, numerical tolerance, graph cover or upper limit on ring size enters the general theorem. The older finite six-ring search still serves as a fast path. The model inputs determine what a yes or a no means.

| Interface | Input and exact conclusion |
|---|---|
| [Join.decideJoin](../../../../TetraStereo/Combinatorics/UniversalJoin.lean) | Any finite list of formulas. Acceptance iff one assignment satisfies each formula. It computes the names it needs. |
| [decideSat](../../../../TetraStereo/Combinatorics/UniversalDecide.lean) | One formula and a covering list of scalar names. Acceptance iff there is a real assignment. Rejection excludes every such assignment. |
| [UniversalStereo.solve](../../../../TetraStereo/Combinatorics/UniversalStereoDecide.lean) | A full atom list and explicit constraints. Acceptance iff an injective placement in three dimensions satisfies the list. |
| [hybrid](../../../../TetraStereo/Combinatorics/UniversalHybrid.lean) | Finite decidable adjacency, full atom list, ordered determinant requests and a hydrogen flag. Acceptance iff a carbon model exists with a full hydrogen completion when requested. |
| [Quantified](../../../../TetraStereo/Combinatorics/UniversalQuantified.lean) | Nested real quantifiers and Boolean connectives. The robust and fixed builders both require a nonempty measurement domain. |

The mixed compiler supports open and closed rational distance and dot-product bounds, bounds on the cosine of a bend, determinant signs, planar E/Z with ordered ligands, and specified exclusions between closed segments. For E/Z the normals use the **same** axis direction. A zero normal fails. Callers supply the ligand order and chemical restrictions. A distance label adds no implicit valence rule. The [four-atom case](../../../../TetraStereo/Combinatorics/UniversalStereoExample.lean) gives rational witnesses separately for a Z request and a strict ligand gap. The Z geometry bounds the squared gap by 132/25, below the requested 144/25. Their conjunction fails.

The carbon model uses unit bonds, tetrahedral incident angles, distinct sites, disjoint nonincident bonds and prescribed ordered hands. The optional shell places four unit rays per carbon with pairwise dot product −1/3. Every carbon at unit distance occupies a ray. Each vacant ray carries a hydrogen. At 154 pm per carbon bond and 109 pm per hydrogen bond the strict nonbonded C–C, nonparent C–H and different-parent H–H tests use squared cutoffs 23,716, 30,361 and 33,856 pm². The [shell equivalence](../../../../TetraStereo/Combinatorics/UniversalShellModel.lean) allows freely oriented shells even at isolated or terminal sites. The general graph compiler covers disconnected, bridged, fused and spiro systems under those rules. For chemical use supply symmetric adjacency.

## What the solver preserves

For a variable x, gather only factors that mention x. Replace that group by the result of existentially quantifying x from its conjunction. Every remaining name in that result occurs beside x in at least one factor entering that elimination step. Untouched factors stay in place. This is the separator theorem in `UniversalJoin`. Induction gives the exact residual relation after *any* partial order of elimination. A separator value is retained only when some common extension exists. Repeating a name is harmless. Direct acyclic assignments can be substituted.

For interval data it matters which variables move. On 1 ≤ t ≤ 2, every t admits some x with x² = t². No one x fits the whole interval. The robust and fixed queries keep these two quantifier orders distinct. Projecting out nuisance variables also retains the admissible set of the remaining measurements.

The [identifiability test](../../../../TetraStereo/Combinatorics/UniversalIdentifiability.lean) asks two separate questions. Does any allowed parameter choice admit a placement? Does any allowed choice rule out every placement? Exactly one yes answer means one conclusion applies across a nonempty family. Two yes answers prove that *every* parameter-independent Boolean answer is wrong on some allowed choice. Two no answers expose an empty input domain. The checker distinguishes all four cases on the three-bridge tolerance example. The report meter starts from the two constructed queries.

The general algorithm expands one variable at a time and treats the rest as symbolic coefficients. It branches on vanishing leading coefficients. For a conjunction with equality polynomials, form their sum of squares F. If F is nonzero, only its distinct real roots need be examined. For one variable elimination a nontrivial equality-only conjunction therefore needs one signed-root query, regardless of the number of equations. If F vanishes identically, the remaining sign conditions still matter. The general sampler includes both tails, the roots of the product of the nonzero polynomials and the roots of its derivative. Between consecutive distinct roots a critical point suffices. The proof includes repeated roots and zero polynomials.

To count a joint pattern, use the weights s²−s, 2−2s² and s²+s on the signs −1, 0 and 1. Each is twice the corresponding indicator. Expansion reduces the count to signed sums over distinct roots. [Sturm–Tarski](../../../../TetraStereo/Combinatorics/UniversalIndex.lean), positive pseudo-remainder scaling and index reciprocity evaluate those sums. All remaining comparisons at a closed sentence use exact rationals. Earlier formal treatments of real quantifier elimination include [Cohen and Mahboubi](https://arxiv.org/abs/1201.3731) and [Kosaian, Tan and Platzer](https://isa-afp.org/entries/Quantifier_Elimination_Hybrid.html).

Every direct carbon constraint has degree at most three. Shell constraints have degree at most two. The [quadratic conversion](../../../../TetraStereo/Combinatorics/UniversalQuadratic.lean) introduces one shared scalar per distinct product subtree. Gate equations stand outside negations. Each original solution extends uniquely, so projection gives a bijection of solution sets. This conversion is optional.

## A measured replay of the three bridges

Use the [synthetic C₆₈H₁₀₂ projection](overlap.html). Each E site contributes either sign of its step and each Z contributes zero. In 0.02 Å units the all-E absolute depths are A = {0,256}, B = {0,260} and C = {2,256,260,518}. The three pairwise depths are 0, 256 and 260. No depth belongs to all three.

The [executable census](../../../../TetraStereo/Combinatorics/UniversalCensus.lean) ran the real decision for all 256 eight-letter words. The [kernel proof](../../../../TetraStereo/Combinatorics/UniversalWordLaw.lean) separately identifies the precise acceptance law. Sites 1–2 agree, sites 3–4 agree, sites 5–7 have even E parity, and site 8 is Z. There are 16 joint words. The separate pair tests add only all-E, giving 17. This replay begins with the signed-step rule. The reduction from the original drawing is described in the earlier note.

For independent errors, give both E sites on path A shoulder heights H−d, and both on B heights H+d. The four sites on C have heights H, H, H and H+2d. Each site has two shoulders. Take H ≥ 4d > 0. Give each individual shoulder on the respective paths error allowances u, v and w in the same units. The exact condition for **some** allowed perturbation to close all-E is

$$
 d \le \min(u,v)+2w
 \quad\lor\quad
 \big(2d\le u+v\ \land\ 2d\le\max(u,v)+2w\big).
$$

The first possibility brings the three paths together near zero. The second brings the two nonzero short-path depths together while keeping a long-path depth in range. [The path proof](../../../../TetraStereo/Combinatorics/UniversalJumps.lean) shows that independent errors fill the whole interval about each signed total. [The shoulder theorem](../../../../TetraStereo/Combinatorics/UniversalShoulders.lean) applies it to this family. With H = 1.29 Å, d = 0.01 Å and equal allowances the first possible closure is at 1/300 Å. If the tolerance itself can range from 0 to 1/200 Å, no one binary answer is valid across that range. This is an existence threshold for the signed depth model with fixed flat bonds. A physical magnitude interpretation uses allowances below the respective nominal heights.

## The lattice result and its historical antecedent

Johannes Dale used modified space-filling models with staggered bonds and described how to trace carbon chains on a diamond lattice. He identified a collision by extending two C–H bonds to full C–C length. His Figure 1b gives a centrosymmetric cyclotetradecane model, and he reported a gap between the six- and fourteen-membered rings in that construction. See [Dale, *Macrocyclic compounds. Part III. Conformations of cycloalkanes and other flexible macrocycles*, J. Chem. Soc. (1963), pp. 93–95](https://doi.org/10.1039/JR9630000093) and the [scanned article](https://electronicsandbooks.com/edt/manual/Magazine/J/Journal%20of%20the%20Chemical%20Society%20%28Resumed%29%20UK/1963/JR9630000093.pdf#page=2). Historical priority for the gap or the shape should not be claimed.

### Why the two tests agree

Take any subset S of diamond lattice sites. Put a hydrogen on each edge from a carbon to an unoccupied site, 109 pm along the 154 pm edge. Call that site a vacancy. The [contact theorem](../../../../TetraStereo/Combinatorics/UniversalVacancy.lean) proves the equivalence of three statements, with no connectedness or finiteness assumption.

1. No two different carbons point to the same vacancy.
2. Every nonparent C–H distance squared exceeds 30,361 pm².
3. Every H–H distance squared on different parents exceeds 33,856 pm².

A shared vacancy gives a C–H pair **exactly** at 30,361 pm² and an H–H pair at 5,400 pm². Equality at the C–H threshold must fail. If vacancies are unshared, the respective squared distances are at least 140,363/3 and 35,656 pm². The C–H bound follows by interpolating between the two endpoint distances to a carbon q. With G equal to three times squared lattice distance in unit-bond coordinates, a hydrogen on the edge from p to r has three times squared distance to q equal to

$$
  6930\,G(p-q)+16786\,G(r-q)-14715.
$$

Here G(p−q) ≥ 3, while G(r−q) ≥ 8 because q cannot be adjacent to r. For the H–H part we use the prior [diamond clearance theorem](../../../../TetraStereo/Combinatorics/DiamondClearance.lean). In particular, either strict test continues to characterize the same subsets at every squared cutoff in its own interval [30,361, 140,363/3) or [5,400, 35,656). The Lean statements use integer cutoffs on the tripled scale. Both upper endpoints are attained by the fourteen-member witness. These identities depend on the lattice and the completion convention.

### Why the next ring has fourteen sites

The [walk theorem](../../../../TetraStereo/Combinatorics/UniversalDiamond.lean) considers a simple polygon with edge vectors from one tetrahedral frame, with alternating sign of the whole frame. It allows arbitrary spatial axes, translation and any valid hydrogen completion. Write the four direction labels as 0,1,2,3. Repeating a label immediately would revisit a carbon. Repeating it three steps later cancels the outer contributions of four successive steps. The two endpoints then share a possible carbon neighbour. In a cycle of length at least eight they have no common graph neighbour. The carbon contact rule excludes an occupied site there, and the two hydrogens aimed at the vacancy violate the H–H test. This is the [local obstruction](../../../../TetraStereo/Combinatorics/UniversalDiamondLocal.lean).

Odd lengths are incompatible with the alternating frame. The [finite search](../../../../TetraStereo/Combinatorics/UniversalDiamondSearch.lean) proves that lengths 8, 10 and 12 cannot close even imposing the two forbidden spacings on a linear word without checking the wraparound. The [fourteen-member witness](../../../../TetraStereo/Combinatorics/UniversalNoCoverCaps.lean) satisfies the full spatial and contact tests. A polygon has no site with three different neighbours, so it is outside the former cover search. The acceptance proof uses explicit coordinates and the general decision theorem. It does not evaluate a 210-variable elimination tree.

For length 14 the [kernel enumeration](../../../../TetraStereo/Combinatorics/UniversalOrbitCounts.lean) treats every ordered pair of distinct initial directions. Each of the 12 pairs has 14 surviving histories after closure and the four wraparound comparisons. The [pattern certificate](../../../../TetraStereo/Combinatorics/UniversalOrbitLaw.lean) checks period seven and a rotation of the half-pattern a b a b c d c with four distinct letters. The [distinctness proof](../../../../TetraStereo/Combinatorics/UniversalDistinct.lean) counts 168 different indexed histories before symmetry reduction. They describe a single direction pattern up to cyclic origin and letter permutation.

There is a short way to understand this count. The tetrahedral directions have only the all-ones linear dependence. Closure and equal numbers of positive and negative steps force the multiplicity of each letter on even and odd sites to agree. With 2m edges, a letter appearing k times on each side therefore needs k even and k odd positions such that *every* cross pair avoids distances 1 and 3 modulo 2m. For m = 4 no partners remain. For m = 5 or 6 the sets of allowed odd partners for two distinct even sites intersect in at most one position. No letter can repeat within a parity class, and four letters cannot fill the even sites.

For m = 7 index the even letters as Eᵢ = w₂ᵢ and opposite odd letters as Oᵢ = w₂ᵢ₊₇. Now Eᵢ can agree only with Oᵢ₋₁, Oᵢ or Oᵢ₊₁. Two distinct even sites share at most two possible partners. The multiplicities are therefore 2,2,2,1. Each repeated pair must occupy adjacent indices and its odd pair must take those very same indices. The singleton agrees as well. Removing the singleton from the seven-cycle leaves a six-site path with a unique perfect matching, hence seven choices of singleton position and 4! letter assignments. This counting argument is an explanatory derivation. Lean checks the half-period both by trace enumeration and by [balance and overlap](../../../../TetraStereo/Combinatorics/UniversalDiamondBalance.lean), using the same local obstruction.

The odd half-period changes the sign of every step. Consequently pᵢ + pᵢ₊₇ is independent of i. The [symmetry proof](../../../../TetraStereo/Combinatorics/UniversalSymmetry.lean) transfers inversion to the hydrogen positions with their parent relation. More generally, two distinct unit carbon neighbours per carbon already make every completed shell invariant under symmetries of the carbon set. This last [transport result](../../../../TetraStereo/Combinatorics/UniversalDiamondInversion.lean) uses no lattice hypothesis.

### An inspectable witness

The word 0101232 repeated twice gives the exported C₁₄H₂₈ placement. The [exact contact minima](../../../../TetraStereo/Combinatorics/UniversalNoCoverGaps.lean) are for this placement. Atom indices start at zero. Hydrogen labels give the parent index and tetrahedral direction.

| Comparison | Pairs | Attaining pair | Minimum squared distance, pm² |
|---|---:|---|---:|
| Nonbonded C–C | 77 | C0, C2 | 189728/3 |
| Nonparent C–H | 364 | C1, H0.1 | 140363/3 |
| Different-parent H–H | 364 | H1.3, H12.0 | 35656 |

[JSON](cyclotetradecane.json) stores integer coordinates in units of pm/√3. [XYZ](cyclotetradecane.xyz) and [SDF](cyclotetradecane.sdf) use Å. The SDF rounds to four decimal places. RDKit 2025.09.6 independently read 42 atoms and 42 single bonds with one fourteen-membered ring. This checks interchange and connectivity. No energy minimization or experimental comparison was used.

## What the runtime proofs count

The [meter](../../../../TetraStereo/Combinatorics/HexagonRuntimeMeter.lean) specifies an arithmetic RAM. Indexed labels, adjacency, domain enumeration and table reads are primitive. A word can hold a reference, label, counter, integer or exact rational. Fixed-size operations have unit cost. A traversal of n entries with body cost k costs 1+n(k+1). The implementation charges for materializing coordinate tables, traversing expressions, copying list prefixes and the stated eager evaluations. Compiled code, Lean elaboration and checking, allocation overhead and integer bit lengths are outside the count. Arbitrary user-supplied implementations of equality and adjacency need not be constant-time. Theorems about the meter prove both its output and its work under these assumptions.

* [General decision](../../../../TetraStereo/Combinatorics/UniversalMeterDecide.lean) has an exact input-dependent recurrence. Each stage charges row extraction plus all pivot tests and control steps. The last rational pass charges every node of the projected formula. A root tally for r remaining sign tests makes exactly 2ʳ queries. An identically zero sum of squares can trigger a separate residual calculation. Branching over symbolic coefficients and joining disjunctive rows can be very expensive.
* [Measured equality replay](../../../../TetraStereo/Combinatorics/UniversalOverlapReplay.lean) compares the same variable traversal with the previous root sampler and with equality aggregation. The all-E problem takes **2,119,799 versus 13,679** charged steps. The outputs are proved equal on every one-variable input. The numerical counts are executable regression checks for this input. They are not elapsed times.
* [Sparse elimination](../../../../TetraStereo/Combinatorics/UniversalMeterJoin.lean) accounts for scope extraction, deduplication, projection, substitutions and masking the separator. For x=y, y=0, x=1, the two orders reject in 313 and 289 steps. The automatic order takes 332 including setup. The three counts are kernel checked.
* [Mixed constraints](../../../../TetraStereo/Combinatorics/UniversalMeterStereo.lean) on n listed atoms and k requests add at most 11n²+15n+117k+6 steps to general elimination. Checking rational coordinates adds at most 11n²+4n+117k+4 to the formula-node count.
* [Full graph decision](../../../../TetraStereo/Combinatorics/UniversalMeterHybrid.lean) charges the symmetry check and optional search, then the general route only on an inconclusive answer. Compilation for n atom entries and h hand requests costs at most 114n⁴+26n²+10n+2h+15 plus 32n³+93n²+92n+11 when hydrogen completion is requested. Building the coordinate list costs 1+83n. The general representation reserves 15 scalar names per atom including the rays. Its exact elimination recurrence is additional.
* [Six-ring fast path](../../../../TetraStereo/Combinatorics/HexagonRuntimeDegree.lean) with degree at most four, no repeated labels and a found cover has a quartic discovery bound. The bare solver has order 2ᶠ(n⁴+h) for f free ring choices. The capped solver has order n⁷+h. The [labelled inventory](../../../../TetraStereo/Combinatorics/HexagonRuntimeInventory.lean) uses a suffix-first binary trie to preserve the deduplication order, including the sense bit. No polynomial bound on arbitrary real elimination follows.

## Verification and remaining scope

The focused entry point [UniversalResults.lean](../../../../TetraStereo/Combinatorics/UniversalResults.lean) includes `graph_decision` and 50 kernel-authority checks. The selected dependency closure contains 134 project modules. It was checked using the existing cache under an aggregate 4 GiB memory limit and zero swap. Lake reported pre-existing changes in cached dependency checkouts. The archive records the selected project sources and the local verification run. It does not bundle a toolchain or dependency caches. This was a focused development build. The release umbrella, external source review and corpus validation remain separate.

Read [the build instructions](../../../../BUILDING.md) first. For a tracked checkout inspect the exact plan with the command below. The [archive](replay.md) also provides a focused replay for an extracted copy.

```sh
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalResults
python3 -B tools/export_cyclotetradecane.py --out tmp/cyclotetradecane
```

**Scope of a chemical claim.** The proofs quantify over any finite ring topology inside the selected mathematical model. They do not infer a chemically complete constraint set from connectivity, choose CIP priorities, test electronic or free-energy stability, predict isolation or assign every IUPAC name. The diamond exclusions only concern the alternating lattice family. A negative answer for that family leaves distorted geometries open. A positive answer supplies existence in the stated model. Chemical use requires independently justified inputs and a model appropriate to the question.
