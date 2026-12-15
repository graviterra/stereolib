# Which tests can certify that a ring always closes?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-guard.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalGuardResults.lean)

In a labelled cube, a strict local angle test excludes one interior bond length. Every rational length in the specified interval passes. The Lean spatial construction holds for sufficiently large indices. A separate interval computation supplies explicit thresholds for the listed examples.

**Companion notes**

- [One missing length in a ring bridge and a cube](guard-bridge.md)
- [Which number bases can see a ring flatten?](guard-precision.md)

**A finite algebraic test set, a cube that forces the bound, and a dependence on the number base**<br>
TetraStereo · 15 December 2026

[Geometric derivation](guard-bridge.md) · [Number bases and the first decimal failures](guard-precision.md) · [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalGuardResults.lean) · [Reproduction package](replay.md)

A single bond in a labeled cube can take every rational length in a prescribed interval and still fail at one interior length. Removing the strict angle test reveals what happens there. A four-membered ring flattens and reverses its signed volume while the ordered hands at the two junctions stay fixed.

The example distinguishes three ways of testing a model. One can sample rational measurements, select algebraic examples from the model, or test a formula that covers the whole interval. The latter two admit exact guarantees here.

## A finite test set for arbitrary incidence patterns

Let $D$ be a set of admissible designs. For each of $m$ questions $w$, let $f_w(u)$ record whether there is a common spatial drawing at design $u$ satisfying all constraints for $w$. A **word** labels one such question. A partial table prescribes a Boolean answer to some words and leaves the others free. All atoms shared by rings in one question have the same coordinates. Different questions can use different drawings of the same design.

Consider a set of designs selected **before** receiving the partial table. Require that testing just those designs always give the right answer.

| Question about the table | Exactly what the selected designs must reproduce | Sharp worst-case size |
|---|---|---|
| Does every design in $D$ match? | Every occurring value of each individual bit | $m$ for $m\ge2$, two for one word, zero for no words |
| Does some design in $D$ match? | Every distinct simultaneous profile $(f_w(u))_w$ | $2^m$ |

For the first row, failure is witnessed by one prescribed entry. Conversely, one can test for any missing value by prescribing its opposite and leaving everything else free. Start with a witness for every occurring bit value. Delete redundant designs. In a remaining set of at least three designs, each design has a word at which only it gives its answer. Two such distinguishing words cannot be the same, because a third design must agree with one of the two Boolean answers. Hence the bound. The zero-word question is vacuous. An empty domain uses zero tests in both rows.

For the second row, a fully prescribed table isolates a single profile. One representative of each profile suffices for all partial tables. For example, if all profiles occur, two complementary designs settle every universal question, while existential questions require all $2^m$ profiles. These bounds apply to explicit sets of representative designs. A symbolic decision procedure can store other information.

[Panel](../../../../TetraStereo/Combinatorics/UniversalGuardPanel.lean) proves these criteria and bounds for arbitrary profile maps. The cube below forces the linear bound with genuine spatial constraints. The exponential example here is a Boolean profile family.

### Computing witnesses, including a proof of absence

For rational polynomial formulas with finite variable lists, the [inverse-design compiler, earlier ZIP](../../packages/universal-design.zip) projects out the coordinates of the pose to give a parameter formula $P_w$. For each word, run the algebraic point extractor twice, on

$$
                    D\land P_w,\qquad D\land\neg P_w.
$$

The second record, when present, names a design where that question has **no** pose. Merely failing to find a pose by local search would give no such certificate. Each record specifies one algebraic tuple. The [bank construction](../../../../TetraStereo/Combinatorics/UniversalGuardAudit.lean) projects once per listed word and charges the two extractions in the arithmetic RAM model. There are at most $2m$ distinct designs. [Reduction](../../../../TetraStereo/Combinatorics/UniversalGuardReduce.lean) proves that the small set above can be chosen from these records.

Without pruning, a table query looks only for a stored counterexample to each prescribed bit. For a list of length $k$ the eager meter gives $1+2k$ steps with constant-time access to table entries. The one-time projection and witness costs can dominate. No bound on physical execution time, on optimal pruning, or on the bit complexity of arbitrary projection follows from this scan. The theorem quantifies over $D$ itself. If an outer specification also requires every point of a manufacturing box to lie in $D$, containment is a separate test.

## The sharp bound on eight sites and one length

Use the [cube construction](guard-bridge.md) with the strict guard on the bend $XBY$. The parameter $r$ is the ordinary length $AV$. For $m\ge2$ choose $N\ge10m$ sufficiently large. Let word $i$, for $0\le i<m$, prescribe the single bend cosine $-1/(N+i)$ at $UAV$. Keep all other rows identical. The common length interval is

$$
               J_N=[1-1/N,\;1-4/(5N)].
$$

At every length in this interval every word succeeds, except that word $i$ fails precisely at

$$
          r_i=\frac{\sqrt{(N+i)^2+1}-1}{N+i}.
$$

The [cluster proof](../../../../TetraStereo/Combinatorics/UniversalGuardCluster.lean) checks the interval inclusions, distinctness and irrationality. Each of these points is forced. Omitting $r_i$ would incorrectly certify the table requiring only word $i$ to succeed. Together the points already witness both values for every word. They form the **unique smallest set**, even if test designs may be arbitrary real numbers. The response matrix on them has zero diagonal and ones everywhere else. At every rational length its row would be all ones.

For a concrete replay run `python3 -B tools/ring_cube_interval.py 1000 --words 100`. It emits the shared template and 100 exact radicals in $[0.999,0.9992]$. The [interval certificate](../../../../validation/check_ring_cube_bounds.py) supports the stated example and the tool's explicit range. The words are different prescribed bend cosines. They are not 100 IUPAC descriptors of one molecule.

A stronger statement concerns the order in which a test set and model are chosen. There exists a **fixed** interval with rational endpoints such that for any preassigned finite set of real probes, all sufficiently large $n$ pass those probes in the interval and every rational probe there, while missing $r_n$. The [Lean proof](../../../../TetraStereo/Combinatorics/UniversalGuardLimit.lean) uses the neighborhood of the ideal cube and $r_n\uparrow1$ from below. The independent interval calculation permits $[0.999,1]$ for every $n\ge1000$. Thus the finite guarantee for a known family cannot be replaced by a universal preassigned grid.

## What changes when the tolerances change?

For a closed success set on a rational box, testing **all** rational tuples is equivalent to testing the continuum. Passing arbitrarily fine uniform meshes also suffices. If a real point fails, every sufficiently fine uniform mesh finds some failure. This gives no fixed finite stopping rule for success.

One sufficient condition is a jointly closed relation for each required word with a compact pose domain, and a jointly open relation for each forbidden word. Projecting out the pose then gives closed success conditions. Compactness and closedness also allow the design center to be reoptimized on each mesh. [The formal statements](../../../../TetraStereo/Combinatorics/UniversalGuardClosed.lean) keep these hypotheses explicit. A strict hand, open cutoff, or unbounded pose domain requires separate treatment.

An even smaller example has three base sites $B,C,A$ forming a unit equilateral triangle. Join each to both tips $X,Y$ using the six edges of $K_{2,3}$. Use unit edges to $B,C$, opposite ordered hands at the tips, $AX=p$, $AY=r$ and the strict condition $\cos XBY>-1/2$. The [mixed Gram calculation](../../../../TetraStereo/Combinatorics/UniversalGuardCage.lean) gives exactly

$$
            0<p^2,r^2<3,\qquad p^2+r^2\ne3 .
$$

The bend margin is a positive multiple of $(p^2+r^2-3)^2$ on the allowed open range. The three base measurements in the [two-length scene](../../../../TetraStereo/Combinatorics/UniversalGuardFanScene.lean) are nonbond distances. With $p=1$ they can be replaced by three incident bend cosines of $1/2$ at $X$, leaving the single missing length $\sqrt2$.

In $[6/5,5/4]^2$ the excluded arc separates two path components. Every rational length pair passes. Clearing denominators would give $a^2+b^2=3c^2$, forcing all three integers divisible by three and hence an infinite descent. Interpolating the two **squared** lengths on the same side of the line and then taking square roots gives the two components in length space. [This proof](../../../../TetraStereo/Combinatorics/UniversalGuardRational.lean) concerns paths of parameters. It does not establish a continuous lift of every such path to poses.

In contrast, with the cube's bend and length both allowed to vary, a rational tilt and a rational length can hit the obstruction together. Which measurements terminate depends on the number base. [The arithmetic note](guard-precision.md) gives exact examples and a search algorithm.

## Scope

Everything here concerns supplied constraints on labeled points and straight bonds. The results distinguish local hand signs, geometric ring pucker and existence of a common pose. They do not infer a physical energy landscape, kinetic accessibility, electronic structure, a measured population, or an IUPAC priority rule. Historical priority has not been assessed.
