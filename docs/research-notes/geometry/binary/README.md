# One exact drawing behind every answer

[Geometry studies](../) · [Download the ZIP](../../packages/universal-binary.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean)

In the signed-jump model, the complete feasibility table determines the signed counts. Counts on the intact graph can still hide differences after deletion. The signed-jump model and the three-dimensional placement model have different hypotheses. The crystal case study uses a fixed graph and bounded displacements.

**Companion notes**

- [Three rational numbers certify a bend under every allowed displacement](angle-certificates.md)
- [Identical counts after every deletion can hide different ring closures](depth-twist.md)
- [When does a ring stop admitting every reconstruction order?](physical-cell.md)
- [How far can a molecule move before a reconstruction order fails?](reconstruction-radius.md)
- [What the complete E/Z table remembers](signed-inverse.md)

The signed examples also have dedicated proof files for [count recovery](../../../../TetraStereo/Combinatorics/UniversalSupportCounts.lean) and [the deletion example](../../../../TetraStereo/Combinatorics/UniversalDepthTwist.lean).

**Compiling variable ring systems into Boolean decisions and coordinate queries** · TetraStereo · 15 December 2026

[Research brief](ring-reconstruction-radius.pdf) · [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean) · [Reproduction package](replay.md) · [Robustness theorem](reconstruction-radius.md) · [Crystal case study](physical-cell.md)

Two questions about a ring can each be feasible and still have no common solution. Asking a fresh existence question for each coordinate could likewise produce a list of numbers that describes no molecule. We want one selected placement whose answers remain consistent under every later measurement.

**Result.** Fix an ordered list of atom labels. Before seeing the bonds, stereochemical readings or numerical cutoffs, one can compile a formula for existence and a family of formulas for reading an exact placement. Whenever the measurements have a common solution, every probe reads the same selected solution. A finite algebraic record describes that point as well. For a fixed compiled formula, the Boolean cost of a query grows at most linearly in the number of input rows and quadratically in their maximum bit width. This statement includes receiving binary addresses, combining interval endpoints and evaluating the projected formula.

The compilation can be enormous. The bit bound concerns the steps **after** compilation. There is no assertion that compilation is practical for 77 atoms, or that an observed crystal structure can be predicted from bond topology.

## 1. What the inputs mean

The [spatial language](../../../../TetraStereo/Combinatorics/UniversalStereo.lean) requires distinct positions in $\mathbb R^3$. Any finite collection of the following observations may share atoms, bonds and rings.

| Observation | Required data |
|---|---|
| Bond or nonbonded separation | Ordinary distance interval |
| Dot product | Ordered triple and a dot-product interval |
| Bend | Ordered triple and a cosine interval with nonzero arms |
| Hand | Origin, ordered neighbors and a strict determinant sign |
| Alkene | Two specified ligand positions, two alkene sites and the requested E/Z reading |
| Disjointness | Two closed straight segments |

Endpoints are rational. Either side can be missing, strict or inclusive. Repeating a constraint with different cutoffs is allowed. Conflicting constraints are retained. The caller supplies the ligands, atom identities and interpretation of these intervals. No valence check, priority assignment, energy minimization or equilibrium assumption is implicit.

## 2. Making topology an input

Strip the bounds from each observation to obtain its *key*. Keep the order of the labels and the orientation choice. Bond and nonbonded distances use the same geometric comparison. A complete list of keys for $n$ labels has
\[
 K=n^2+2n^3+5n^4
\]
entries. The last term contains both hands, both alkene choices and disjointness. Repeated atom indices are deliberately included. Even an invalid bend with a zero arm must retain its meaning. A smaller list of $K$ keys is sufficient whenever it covers every row that will be requested.

For each key, a [loader](../../../../TetraStereo/Combinatorics/UniversalBinaryLoad.lean) keeps five rational values. One says whether the key occurs at all. The other four encode each endpoint and its status, with $0$ for missing, $1$ for closed and $-1$ for open. Repeated intervals are intersected by taking the largest lower bound and smallest upper bound. On equality a strict bound wins. This selects existing endpoints without increasing input precision. A present but unbounded bend still demands two nonzero rays. An absent bend makes no demand.

[Finite table and equivalence](../../../../TetraStereo/Combinatorics/UniversalBinaryTable.lean) · [Endpoint width](../../../../TetraStereo/Combinatorics/UniversalBinaryWidth.lean) · [Polynomial comparisons](../../../../TetraStereo/Combinatorics/UniversalBinaryPorts.lean) · [All readings](../../../../TetraStereo/Combinatorics/UniversalBinaryReadings.lean)

The resulting formula $F(x,p)$ uses one tuple $x$ of $3n$ real coordinates and public readings $p$. For distances and cosines, $u\mapsto u|u|$ removes square roots while preserving order across zero. Selection of the sign is inside the formula. Projecting away $x$ gives an [existence program](../../../../TetraStereo/Combinatorics/UniversalBinaryProject.lean) depending only on the label list and the fixed key list. Changing the topology changes the data $p$. There is no decomposition into separate rings.

## 3. Selecting one solution even in an unbounded open set

Existence of a definable choice for a nonempty fiber is classical. See [Michel Coste, *An Introduction to O-minimal Geometry*, Theorem 3.1](https://arxiv.org/pdf/2611.32426#page=26). The construction here provides a particular choice, proves it in Lean and exposes it through queries on binary inputs.

Move the negations through $F$ to obtain a positive combination of weak and strict polynomial inequalities. Introduce **one** extra variable $t$ with
\[
 0<t\le1,\qquad -1\le t x_i\le1\quad\hbox{for all coordinates }i.
\]
Leave weak inequalities unchanged. Replace $a<b$ by $a+t\le b$. For any feasible $x$ some sufficiently small $t>0$ works, since there are only finitely many coordinates and strict comparisons. Conversely every accepted pair $(t,x)$ satisfies the original problem.

Choose the lexicographically greatest tuple $(t,x_1,\ldots,x_{3n})$. Why does that point exist? Start with any accepted pair with $t=t_0$. Restricting to $t\ge t_0$ cannot remove any better point. In that slice every coordinate has absolute value at most $1/t_0$, and all remaining comparisons describe a closed set. The slice is compact. Successive maxima therefore exist, and the tuple is unique. The proof uses $t_0$ only to establish compactness. No feasible point has to be supplied to the program.

[Strict margins](../../../../TetraStereo/Combinatorics/UniversalEnergyComponentCountMargins.lean) · [Compactness](../../../../TetraStereo/Combinatorics/UniversalBinaryCompact.lean) · [Selection](../../../../TetraStereo/Combinatorics/UniversalBinarySelect.lean)

Algorithmically, keep the feasible tuples for which no lexicographically greater competitor with the same public parameters exists. [Eliminate the competitor](../../../../TetraStereo/Combinatorics/UniversalBinaryLex.lean). Call this new formula $S(t,x,p)$. It has exactly one solution for feasible $p$.

For any polynomial observation $G(x,q)$ with its own data $q$, compile
\[
 A_G(p,q)=\exists t,x\quad S(t,x,p)\land G(x,q).
\]
The observation is introduced **after** selection. Thus the answer cannot change which point is selected. When the source is infeasible all probes are false. Use the existence program to distinguish this from a false reading on a feasible point.

* [Fixed answers](../../../../TetraStereo/Combinatorics/UniversalBinaryObserve.lean) allow disjoint names for the measurement and probe data.
* [Rational cuts](../../../../TetraStereo/Combinatorics/UniversalBinaryCuts.lean) use the probe $x_i<q$ for any rational $q$. All cuts together determine exactly one placement by density of the rationals.
* [The finite record](../../../../TetraStereo/Combinatorics/UniversalBinaryRecord.lean) substitutes rational data into $S$ and uses the existing root producer. Its coordinates are real algebraic numbers. The theorem `joint_result` binds this record, the original feasibility result and all later polynomial probes to the same tuple.

This is a reproducible selection rule. Its margin depends on syntax and units, and the coordinate order can affect its output. It does not assign molecular stability, a favored conformation or a label-independent canonical pose.

## 4. Counting Boolean gates

Each external rational is encoded as $(p-n)/d$ using three unsigned little-endian words padded to a public width $B\ge1$, with $d>0$. The canonical encoding puts the numerator magnitude in one channel. Intermediate values may use both. Products, sums and comparisons use only two-input AND, OR, XOR and one-input NOT. Wiring, fan-out and constants are free. Neither cancellation nor greatest common divisor reduction is required.

[Word arithmetic](../../../../TetraStereo/Combinatorics/UniversalBinaryWord.lean) · [Fractions](../../../../TetraStereo/Combinatorics/UniversalBinaryRational.lean) · [Formula bound](../../../../TetraStereo/Combinatorics/UniversalBinaryEval.lean) · [Equal counts at fixed widths](../../../../TetraStereo/Combinatorics/UniversalBinaryShape.lean)

Addition costs five gates per bit of the longer input. Multiplication of $u$ and $v$ bits costs at most $11uv$ gates. Widths of rational results grow at most additively plus two. Giving each leaf its width plus two and each internal operation one unit lets a quadratic budget pay for the two subexpressions and the product of their widths. Costs add across independent comparisons.

For $m$ indexed rows, $K$ keys, $A=\operatorname{bitlength}(K)$ and a compiled formula $H$ with $N$ syntax nodes and largest literal width $L$, the exact gate count is
\[
 K\{m(12A+2)+\operatorname{loadCost}(B,m)\}+\operatorname{gates}(B,H).
\]
The first term decodes and loads the input. Each row carries the index of its key in the public list. The last term is computed structurally, independently of the payload. Lean proves the upper bound
\[
 K\{m(12A+2)+10000(m+1)(B+1)^2\}+
 2000\big((\max(B,L)+2)N\big)^2 .
\]
Every probe is charged for a fresh load. The bound covers valid encoded rows and probes with adequate width. A fixed probe schema includes its own public numerical parameters in the width bound. A different polynomial probe schema can require a new compilation.

[Address decoder](../../../../TetraStereo/Combinatorics/UniversalBinaryIndexed.lean) · [Online bounds](../../../../TetraStereo/Combinatorics/UniversalBinaryOnline.lean) · [Probe composition](../../../../TetraStereo/Combinatorics/UniversalBinaryDrawing.lean)

The cost of projection on a prepared source formula and the cost of producing a finite record from a prepared selected formula are separately metered in the arithmetic RAM model. The online gate proof does not include building those formulas, compiling all projections, converting arbitrary external chemical files, validating untrusted bitstrings or finding rational certificates. Gate counts describe a specific Boolean evaluation strategy, without a hardware timing claim.

## 5. Two checks of scope

**Four sites.** Take the [existing geometric example](../../../../TetraStereo/Combinatorics/UniversalStereoExample.lean) with ligand arms of length one, alkene length $4/5$ and bend cosines $-3/5$. A Z reading is feasible. So is a ligand separation above $12/5$. Together they are impossible. [Lean proves](../../../../TetraStereo/Combinatorics/UniversalBinaryExample.lean) all three outcomes with the same nine keys, nine input rows and five-bit words by duplicating the extra observation in the single-request controls. Their gate counts are equal. This proof uses the circuit semantics and the original geometry theorem. The full four-site projection was not expanded in a timing run.

**Seventy-seven sites.** The [crystal audit](physical-cell.md) starts from experimental positions. It verifies perturbation claims on an eight-cycle graph, including [three rational multipliers per bend](angle-certificates.md). A separate [seven-input gate checker](../../../../TetraStereo/Combinatorics/UniversalBinaryStressCircuit.lean) is proved equivalent to the polynomial test. The Python replay checks the rational certificate on every bend. It does not run full coordinate elimination on the crystal.

The present work covers arbitrary finite ring intersections in the stated geometric language. A chemically faithful map from a real structure, measurement process or name to that language requires other evidence. No historical priority claim is made.
