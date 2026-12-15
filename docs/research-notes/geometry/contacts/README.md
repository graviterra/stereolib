# When can one ring geometry represent every feasible parity pattern?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-contacts.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalContactResults.lean)

Research note · TetraStereo · 15 December 2026

[Lean results](../../../../TetraStereo/Combinatorics/UniversalContactResults.lean) · [Exact arithmetic audit](../../../../tools/ring_contact_audit.py) · [Reproduction archive](replay.md)

## Finding

A remote contact can prevent a local orientation change. In a six-site example, raising one lower bound from $48/25$ to $2$ leaves the two specified endpoint poses feasible but puts them in different path components. All distance constraints incident to the reversing site stay fixed. The number of components doubles from two to four.

The example leads to two different questions.

* **One shared frame.** For any graph of closed distance bands between the movable sites of a normalized fan, a single parameter, rational for rational input, preserves all feasible weak sign patterns. A signed graph then decides existence, gives representatives and counts path components. Even with a distinct-site requirement, one appropriately chosen parameter still suffices for existence.
* **Many coupled parameters.** When can one tuple represent all attainable contact parities, uniformly over the choice of contact bands and upper bounds? For finitely many coordinates below four and finitely many contacts, the answer is exact. **The parameter domain must be closed under coordinatewise maximum.** This criterion concerns the parameters each contact reads. Translating a general polycycle to that form requires a separate proof that the chosen coordinates describe a common spatial placement.

A common parameter fixes a length, or a tuple of lengths. Different poses at those lengths can carry different signs. The claim lets us search once for the lengths and then ask which sign choices work there.

## 1. The model and the six-site test

Work in $\mathbb R^3$ with labelled anchors $A,B,C$ and a nonempty finite list of tips $X_i$. A normalized fan imposes

$$
0<l\le s=\lVert A-B\rVert^2\le L,\qquad
AC=BC=AX_i=BX_i=1,\qquad \lVert C-X_i\rVert^2=k_i>0 .
$$

Each tip forms a tetrahedron on $ABC$, possibly flat. Allow any list of additional closed **squared-distance** bands $l_e\le d_{ij}=\lVert X_i-X_j\rVert^2\le h_e$. Loops and repeated contacts count as supplied. Inverted bands fail. The list need not contain every pair. A weak mark records the sign of
$V_i=\det(B-A,C-A,X_i-A)$, with both marks legal at zero. These marks are geometric choices. Assigning a chemical descriptor such as E or Z would also require ligand priorities and appropriate chemical semantics.

For the [rational example](../../../../TetraStereo/Combinatorics/UniversalContactRational.lean), take $l=1,L=2$ and $k=(256/125,32/25,32/25)$. Both contacts from tip 0 use $[1/4,3]$. The contact between tips 1 and 2 uses $[r,4]$. Choose

$$
\begin{aligned}
 A&=(3/5,0,0),& B&=(-3/5,0,0),& C&=(0,4/5,0),\\
 X_0&=(0,-12/25,\pm16/25),&
 X_1&=(0,0,-4/5),& X_2&=(0,0,4/5).
\end{aligned}
$$

A reversal of tip 0 requires it to become flat. This forces $s=4-256/125=244/125$. At that value the greatest possible squared separation of tips 1 and 2 is $48/25$. Their starting and ending squared separation is $64/25$. The calculation gives an obstruction, and the [path proof](../../../../TetraStereo/Combinatorics/UniversalContactSafeReplay.lean) proves sufficiency even with distinct labelled sites.

| Remote floor $r$ | Specified endpoints | Distinct-site path between them | Full system, allowing coincidences unless excluded by contacts |
|---|---|---|---|
| $48/25$ | Both fit | Yes | 2 components, maximum $s=244/125$ |
| $2$ | Both fit | No | 4 components, maximum $s=1852/975$ |
| $3$ | Both fail | Invalid input poses | No realization |

In the first two rows the positive floor already excludes the only possible tip coincidence. The [component and feasibility replays](../../../../TetraStereo/Combinatorics/UniversalContactReplay.lean) evaluate the algorithms inside Lean. For every rational $r$ the two given poses pass exactly when $r\le64/25$, and a path exists exactly when $r\le48/25$. An invalid endpoint alone cannot decide whether some other pose exists.

A simpler variant suggested during the Fable review uses $k=(2,1,1)$, the two incident bands $[1/3,3]$, and $s=1$ at the endpoints. The incident squared distances exchange $1/3$ and $3$. The remote squared distance is $8/3$ at the ends and at most $2$ at the reversal. The [real-parameter proof](../../../../TetraStereo/Combinatorics/UniversalContactRemoteThreshold.lean) establishes both thresholds including equality.

## 2. Why one value works

Write $u=4-s$. The unit-distance conditions put $C$ and every tip on a circle in the perpendicular bisector of $AB$, with squared diameter $u$. For a pair with $a=k_i,b=k_j$, the [mixed determinant identity](../../../../TetraStereo/Combinatorics/UniversalContactIdentity.lean) gives

$$
 s\{u(a+b-d)-2ab\}=8V_iV_j,\qquad
 u\{4ab-(a+b-d)^2\}=4abd .
$$

The two squared distances for equal and opposite marks are

$$
 d_\pm=a+b-\frac{2ab\ \pm\ \sqrt{4ab(u-a)(u-b)}}{u}.
$$

The plus sign gives the smaller distance. Their product is $(a-b)^2$ and their sum is $2(a+b)-4ab/u$. The sum decreases with $s$. The [two roots move inward](../../../../TetraStereo/Combinatorics/UniversalContactNested.lean) around their fixed geometric mean $|a-b|$. They can coincide at a flat tip. A positive contact value determines $s$ uniquely even when the branch is unknown.

This explains the key implication. Suppose a branch passes an interval at $s$, and either branch passes it at $t\ge s$. The original branch at $t$ lies between its value at $s$ and the passing value at $t$. It therefore still passes, as it does throughout the intervening segment. The interval assumption is doing real work.

### Computing the largest simultaneous value

For each band project the geometric mean into that band and solve the circle equation once. Set

$$
 H=\min(L,4-\max_i k_i),\quad
 D_e=\max(l_e,\min(h_e,|a-b|)),\quad
 T_e=4-\frac{4abD_e}{4ab-(a+b-D_e)^2},\quad
 S=\min(\{H\}\cup\{T_e:e\text{ listed}\}).
$$

The implementation uses total division with $x/0=0$. A zero denominator gives $T_e=4$, which leaves the intrinsic cap unchanged. For an attainable band the projected value lies between the roots at every passing parameter. That bracketing condition is affine in $4-s$ by the circle equation. It persists up to the capped event. If the band lies above or below the geometric mean, its passing branch moves toward the projected endpoint. If the band contains the mean, both branches move toward a value in the band. This proves [transfer through the minimum](../../../../TetraStereo/Combinatorics/UniversalContactCommon.lean) for every attainable word. It also proves that no solution can exceed $S$.

The formula alone is insufficient. Reject if $S<l$, then test each branch of every contact at $S$. Rational inputs need only rational comparisons. The [comparison](../../../../TetraStereo/Combinatorics/UniversalContactCompare.lean) uses the increasing function $q\mapsto q|q|$ to compare signed square roots without losing their signs. Two permissions give no restriction. One gives an equality or inequality of sign bits. Zero permissions reject. The remaining condition is that no closed walk has odd required XOR. This is the balance condition of [Harary's signed graph theory](https://doi.org/10.1307/mmj/1028989917). The geometric work is what licenses a single such test.

### Reconstruction and components

For a permitted sign assignment choose
$$
 A=(-\sqrt{s}/2,0,0),\quad B=(\sqrt{s}/2,0,0),\quad C=(0,\sqrt{u}/2,0),
 \qquad X_i=(0,(1/2-k_i/u)\sqrt u,\pm\sqrt{k_i-k_i^2/u}).
$$
At $S$ a [certificate](../../../../TetraStereo/Combinatorics/UniversalContactCertificate.lean) carries a table of representative labels and parity offsets. One free bit per graph component sets all the marks. A [coordinate query](../../../../TetraStereo/Combinatorics/UniversalContactWitness.lean) returns exact entries $c\sqrt d$ with rational $c,d$. Every returned pose satisfies the listed distances, and each feasible pose has a path to at least one of the representatives.

A tip is live if $S<4-k_i$. Its determinant cannot vanish. For two feasible poses the [path criterion](../../../../TetraStereo/Combinatorics/UniversalContactComponents.lean) is agreement on all live signs. Necessity follows by continuity. For sufficiency, move the two marked poses to the common value. There they agree up to frame placement because the remaining tips are flat. The lifts respect the contact intervals throughout. Equivalently, a necessary reversal can pass through a single compatible [flat configuration](../../../../TetraStereo/Combinatorics/UniversalContactWaypoint.lean).

In a nonempty system the number of labelled spatial path components is $2^c$, where $c$ counts components of the forced parity graph containing at least one live tip, including isolated live vertices. Bits attached only to flat sites create no separate component. This counts path components in a continuous space. [Liberti, Masson, Lee, Lavor and Mucherino](https://arxiv.org/abs/1010.1834) prove a related power-of-two result with probability one for discrete distance-geometry solution counts. Here the exponent is explicit and flat cases are included.

## 3. Distinct sites change the decision

For equal parameters $k_i=k_j$, two distinct tips require opposite marks **and** $s<4-k_i$. At equality they coincide for either choice of marks. Distinct parameters already exclude coincidence. Positivity guarantees separation from the three anchors.

This strict inequality can remove the largest weak solution. It would be incorrect simply to reject when that happens. The [single-test proof](../../../../TetraStereo/Combinatorics/UniversalContactOne.lean) works as follows.

1. If all tie inequalities hold at $S$, use $S$.
2. Otherwise take the largest of $l$ and all contact events for either band endpoint strictly below $S$. Call the result $P$.
3. Test the chosen value in $[l,S]$ once, adding forced opposite signs and checking strictness for every pair of distinct tips with equal parameters.

To see completeness, take any injective pose, fix its weak marking, and move to the least parameter of the corresponding **closed** marked cell. The contact equations put that endpoint at a candidate event or an endpoint of the parameter range. Moving downward preserves the strict tie inequalities. When the fallback is needed, the cell starts strictly below $S$, so $P$ dominates its start. The transfer theorem carries the marking forward to $P$, which is still strictly below $S$. If $l\ge S$ and the fallback is needed, the final range or strictness check rejects. The [metered scan](../../../../TetraStereo/Combinatorics/UniversalContactPred.lean) can include extraneous events below $S$ without changing the proof.

For example, take two tips with $k_1=k_2=32/25$, $1\le s\le3$, and one band $[0,1]$. The weak maximum $68/25$ collides. At $6204/2575$ there is a distinct solution. Changing the band to $[0,0]$ still allows a weak solution but makes the distinct problem impossible. The compiler replay checks both answers.

There is also a useful [intersection theorem for motion](../../../../TetraStereo/Combinatorics/UniversalContactSafe.lean). For the same two endpoints in this fan, a path satisfying both the interval contacts and injectivity exists exactly when one path satisfies the contacts and some path satisfies injectivity, each respecting the underlying fan. If the signs are compatible, a path with no overshoot preserves all the required positive separations. Otherwise an injective reversal forces the maximum $k_i$ to occur at just one tip, which prevents tied tips from flattening. Exchanging two equal tips is a control where the unconstrained path exists and the injective path fails. The ordinary component count must therefore be used with care when extra distinctness requirements are added.

## 4. A criterion for coupled parameters

Consider a domain $D\subseteq(-\infty,4)^I$. Each coordinate represents one possible squared base parameter, with positive lower bounds included in $D$ when modelling physical distances. Each contact reads a single coordinate $x_{i(e)}$, has positive tip parameters $a_e,b_e$, imposes a cap $H_e\le\min(4-a_e,4-b_e)$ and tests membership of the selected branch in a closed real band. An additional vector $w$ imposes $x\le w$. A word chooses one branch per contact.

**Finite theorem.** For finite $I$, the following properties are equivalent.

1. For every cap vector and every finite family of these contacts, if any word is feasible then there exists one tuple in $D$ below the caps at which **every** feasible word works.
2. Whenever $x,y\in D$, the tuple $x\vee y$, with entries $\max(x_i,y_i)$, belongs to $D$.

The [finite proof](../../../../TetraStereo/Combinatorics/UniversalContactFinite.lean) requires no compactness. Start with the set of tuples where each contact admits at least one branch. This set inherits closure under maxima since each selected coordinate comes from one of the two inputs. A permission already present cannot be lost when replacing two tuples by their maximum. Starting at any such tuple, for each contact add at most one witness for its other branch if available. The final maximum preserves every attainable permission. A parameter-independent constraint on the words, such as requiring consistency with global signs, is automatically preserved. This argument combines supplied witnesses. It does not provide an algorithm for acquiring witnesses in an arbitrary domain.

**Why the converse is geometric.** Given two tuples $x,y$, put $w=x\vee y$. At coordinate $i$ choose $d=(4-w_i)/3$, tip parameters $d,2d$, cap $w_i$, and band $[0,4-w_i]$. The tips are distinct and nonflat. The [scaled contact](../../../../TetraStereo/Combinatorics/UniversalContactScale.lean) permits equal signs everywhere below or at the cap. Opposite signs pass exactly at the cap. For $x$, choose opposite at every coordinate where $x_i=w_i$ and equal elsewhere. Do the same for $y$. Both words are feasible. A common tuple must attain $w_i$ in every coordinate because at least one word demands it there. Hence $w\in D$. The test uses rational bands when the cap vector is rational.

For a concrete failure take $D=\{(1,3/2),(3/2,1)\}$. With the same probe on each coordinate at cap $3/2$, the words “equal, opposite” and “opposite, equal” occur at different points. Their only possible shared tuple would be $(3/2,3/2)$, which is missing. Necessity concerns the freedom to choose contacts. A particular fixed collection can admit a common tuple on a domain that fails this criterion.

Closure under maximum is established in constraint satisfaction, including [Jeavons and Cooper's work on ordered domains](https://www.sciencedirect.com/science/article/pii/0004370295001077). The question addressed here is whether these particular geometric observations can **detect** every missing maximum, and whether one tuple can preserve all attainable words. The detector gives that converse. No claim of historical priority is made.

### Arbitrarily many contacts

For a compact domain the [greatest locally admissible tuple](../../../../TetraStereo/Combinatorics/UniversalContactJoin.lean) exists whenever that set is nonempty and closed under binary maxima. The [compact equivalence](../../../../TetraStereo/Combinatorics/UniversalContactCriterion.lean) holds even for infinite families.

Compactness can also be removed. For every nonempty $A\subseteq D$ having a finite real pointwise supremum $s$, require

$$
 \exists z\in D,\qquad z\le s,\qquad z_i=s_i\quad\text{whenever }s_i<4.
$$

The [arbitrary-family theorem](../../../../TetraStereo/Combinatorics/UniversalContactArbitrary.lean) identifies this condition exactly with the uniform property for unrestricted families of these coordinate contacts. It even allows general real domains in the parameter statement. A coordinate whose supremum reaches four cannot be read by a contact valid on the whole family, since each contact comes with a strict cap below four. If each coordinate of $D$ has an upper bound strictly below four, the condition simplifies to closure under **all nonempty pointwise suprema**.

For necessity set $w=s$. At each readable coordinate $i$ use cap $H_e=s_i$. For each $x\in A$, use the [upper distance of the opposite branch at $x_i$](../../../../TetraStereo/Combinatorics/UniversalContactLower.lean) as the contact ceiling. The opposite bit now means $z_i\ge x_i$, while the other bit always passes below the cap. All these requirements together force the supremum. These upper distances may be irrational. For sufficiency take $A$ to be the locally admissible tuples. At every read coordinate the two closed branch sets have closed union. Their union contains the coordinate supremum. The required tuple thus accepts at least one bit at every contact, and upward transfer preserves all previously available bits. The detailed proof is in [UniversalContactSup](../../../../TetraStereo/Combinatorics/UniversalContactSup.lean).

For example, $[1,2)$ passes the finite test. An infinite list of probes forcing values successively closer to two defeats the uniform property. Each finite group can be satisfied as required, while no common value can carry all the attainable words of the infinite family.

## 5. What local checking misses

**A disconnected screen.** Take three tips with parameters $1,2,3/2$ and $1\le s\le12/7$. For the first pair allow exactly the squared distances $\{1/3,2\}$. Require both distances to the third tip to lie in $[0,1/2]$. The first pair has distance roots $1/3,3$ at $1$ and $1/2,2$ at $12/7$. Its permission changes from equal to opposite. Both other contacts force equal signs. Every contact separately admits $12/7$. The [injective spatial proof](../../../../TetraStereo/Combinatorics/UniversalContactGap.lean) shows that all three hold together exactly at $s=1$. The first screen is disconnected. Extending the interval algorithm to such screens without changing the proof would give a false negative.

**No fixed limit on the size of checked subsets.** Number tips from zero. Choose $k_j=1-1/(4(j+1))$ and $1\le s\le2$. Throughout the interval, equal signs give squared separation at most $1/4$ and opposite signs at least $3/2$. Thus the same two bands $[0,1/2]$ and $[1,4]$ [encode arbitrary signed graphs](../../../../TetraStereo/Combinatorics/UniversalContactEncoding.lean) with distinct tip parameters. On an odd cycle demand opposite signs at every edge. Removing any one edge permits an injective pose at every parameter. The whole cycle is impossible.

The [compiled theorem](../../../../TetraStereo/Combinatorics/UniversalContactCompilerSublist.lean) goes further. For each $m$, it constructs an unsatisfiable constraint list such that **every sublist of length at most $m$** is satisfiable on the same labels, even when sublists can discard frame constraints. The number of sites grows with $m$. The shared anchors are geometric references and need not be ordinary carbon atoms. The construction imposes neither a valence bound nor a uniform minimum separation between all sites. An obstruction of unbounded size can still be detected by a polynomial graph test.

## 6. Runtime, evidence and chemical scope

For rational data let $n$ be the length of the supplied exhaustive tip list, $m$ the length of the contact list. In the two full decisions $n$ is the number of typed tips. They generate their own complete list and ignore any auxiliary list in the record. The Cartesian row with a supplied list uses each tip exactly once. All counts below are proved for an eager unit-cost arithmetic RAM with direct access to input fields. The meter charges rational operations, comparisons, visits and control flow. Bit complexity, parsing, storage allocation, evaluation time in Lean and the cost of preparing the input records are outside it.

| Operation | Exact steps |
|---|---:|
| Ordinary existence | $7n+m(10n+117)+19$ |
| Parameter and sign table | $7n+m(10n+119)+22$ |
| Query one anchor or one tip from a certificate | $4$ or $3n+16$ |
| Ordinary component count, returned as an exponent | $5n^2+16n+m(10n+119)+26$ |
| Ordinary Cartesian endpoint validation and motion | $149n+62m+103$ |
| Full distinct-site existence | $10n^3+57n^2+12n+m(10n+153)+33$ |
| Full distinct-site Cartesian endpoint validation and motion | $18n^2+170n+62m+128$ |

The [full decisions](../../../../TetraStereo/Combinatorics/UniversalContactFull.lean) distinguish invalid input, a negative answer and a positive answer. Empty tip types and nonpositive $l$ or $k_i$ are invalid. A motion query also validates both endpoint poses. The algorithms decide the semantics of the [compiled fan constraints](../../../../TetraStereo/Combinatorics/UniversalContactCompilerBase.lean), which include site injectivity. Their runtime does not include running a separate general polynomial solver. [Projection](../../../../TetraStereo/Combinatorics/UniversalContactCompiler.lean) gives necessary tests for larger systems that contain the same constraints. Acceptance on a part does not establish existence of a global placement.

The [independent audit](../../../../tools/ring_contact_audit.py) compares a Python implementation of the ordinary one-value test against an exact rational subdivision. The reference evaluates a quadratic and its derivative at each bound, samples every cut and intervening interval, enumerates sign words, and joins neighboring pieces through common words or flat poses. It checks the maximum parameter and the entire partition by path component. This is an algorithm comparison, independent of the kernel checks.

| Combined audit, counting the 19 fixed cases once | Count |
|---|---:|
| Seeded random draws | 30,000 |
| Total systems | 30,019 |
| Contact entries | 135,118 |
| Parameter strata sampled | 129,799 |
| Sign words tested across strata | 2,919,060 |
| Feasible / infeasible | 16,941 / 13,078 |
| Feasible with more sign words than components | 9,407 |
| Maximum strictly inside the parameter band | 3,504 |
| Mismatches | 0 |

The random generator uses up to six tips. It includes degeneracies, repeated contacts, inverted bands and exact endpoint equalities. To reproduce the counts from the repository root, run the following three commands. For additive totals combine the two random runs and subtract the first run once.

~~~sh
python3 -B tools/ring_contact_audit.py 0 142857
python3 -B tools/ring_contact_audit.py 20000 142857
python3 -B tools/ring_contact_audit.py 10000 1729
~~~

The focused Lean entry point checks 77 results across a dependency closure of 147 project modules. The [build rules](../../../../BUILDING.md) require a bounded helper and an enforced aggregate memory limit. The archive includes its plan, log, sources and checksums. The verification used an existing cache and Lake reported locally modified dependencies. A clean build from the public dependency revisions remains a separate check.

### What remains open

The finite criterion is a test of the **domain and form of the observations**. Knowing a contact graph by itself does not supply either. For a physical multiring application the next requirement is a representation theorem showing that local frames glue to common atom coordinates and that every additional constraint is accounted for. A contact reading two coupled coordinates need not have the transfer property proved here. The fan models treat labelled points, allow segment crossings, and do not predict bond energetics, strain, lifetimes or isolability. There is no empirical validation of this geometric family as a universal model of chemistry. Full chemical realizability, general stereochemical naming and a verified runtime for arbitrary ring systems remain open.
