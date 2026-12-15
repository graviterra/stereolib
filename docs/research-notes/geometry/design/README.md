# Which lengths give exactly the requested stereochemistry?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-design.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalDesignResults.lean)

A three-length design permits its requested Z reading everywhere in a closed box except at one point with an irrational coordinate. The construction uses exact supplied geometric constraints. It makes no claim about synthesis or laboratory stability.

**Companion notes**

- [Arithmetic at one center, read on connected rings](design-angles.md)
- [A ring that passes every rational test and fails at one point](design-corner.md)
- [Two forbidden hands fix an irrational bond length](design-irrational.md)

**Inverse design for finite spatial ring systems** · TetraStereo · 15 December 2026

[One missed point in a closed box](design-corner.md) · [A six-site example](design-irrational.md) · [Arithmetic with angles](design-angles.md) · [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalDesignResults.lean) · [Reproduction package](replay.md)

One question asks whether a ring can close. Another asks which common lengths allow every requested closure **and exclude every forbidden one**. In the second question even a single absent E reading can fix a length exactly. This note treats absence as a proof that no drawing exists. Experimental nonobservation by itself cannot supply that premise.

The principal results concern a geometric model with supplied local relations. The examples use synthetic constraints. No classification of molecular stability or new rule for CIP priority is assumed.

| Question | Result in this model |
|---|---|
| What design parameters fit a partial table? | An exact quantifier-free region, with algebraic selection and individual drawings at the same design |
| Which sets of ordinary lengths can occur? | Exactly the rational semialgebraic sets in the positive orthant when auxiliary observations are allowed |
| How hard is one drawing, an exact design, or a closed-box design? | The three decision problems are complete for $\exists\mathbb R$, $\exists\forall\mathbb R$ and $\exists\forall\exists\mathbb R$, respectively, for explicit inputs |
| What does rational testing miss? | A closed three-length box can fail at just one point of arbitrarily high degree |
| What survives noisy readings? | Exactly the functions constant on each component of the report-overlap graph |

## 1. The quantifiers fix the meaning

Let $W$ be a finite list of possible requests, such as fully specified E/Z words, $u$ the shared design vector, and $D(u)$ its domain. For one request $w$, $F_w(x,u)$ requires simultaneous realization of every local constraint in the **same** coordinates $x$. Define
\[
 P_w(u)=\exists x\, F_w(x,u),\qquad
 S_T=\{u:D(u)\wedge\bigwedge_{T_w=+}P_w(u)
                       \wedge\bigwedge_{T_w=-}\neg P_w(u)\}.
\]
Unspecified entries contribute no test. The local sets intersect in coordinate space before projection. Across different words we intersect or complement the projections in design space. This order matters twice. Giving each local constraint its own incompatible pose can accept a false closure. Asking for a single bad pose where a word fails can wrongly reject a word that has a good pose elsewhere.

For example, let E require $x+y^2=0$ with shared $x$ and private $y$. At $x=0$, $y=1$ fails but $y=0$ succeeds. E is excluded exactly at $x>0$. The [quantified replay](../../../../validation/check_ring_design_forall.py) includes both candidates at identical ordinary length $3/2$.

The [spatial compiler](../../../../TetraStereo/Combinatorics/UniversalDesignSpatial.lean) covers any finite incidence pattern of distinct labelled sites, bond and nonbond distance bands, dot products, bend cosines, ordered handedness, planar E/Z with chosen ligands and specified disjoint closed segments. A common polynomial law can link the parameters to the positions. In particular a length parameter satisfies $u_i\ge0$ and $u_i^2=\|p_a-p_b\|^2$. Each word is a separate pose. There is no ring-size, cycle-rank or junction restriction in the formula construction.

The [inverse compiler](../../../../TetraStereo/Combinatorics/UniversalDesignTable.lean) projects all private variables and constructs $S_T$. Its rejection result is equivalent to emptiness. Otherwise it selects a record denoting one algebraic tuple. The [drawing program](../../../../TetraStereo/Combinatorics/UniversalDesignRecord.lean) binds that record before solving for any requested or unobserved word. [synth_joint](../../../../TetraStereo/Combinatorics/UniversalDesignLanguages.lean) proves that all successful records at that design denote actual poses with algebraic coordinates. Uniqueness refers to the tuple named by a record. The design region and the set of poses may each have infinitely many members.

## 2. The exact expressive boundary with auxiliary observations

A rational semialgebraic set is described by a finite Boolean combination of polynomial equalities and inequalities with rational coefficients. The projection above proves necessity. The converse needs a way for the angular apparatus to read an **ordinary length**.

Use the [one-center construction](design-angles.md). Its positive rays represent arbitrary real circuit values. In particular a wire $t$ carries a positive multiple of $P_t=(1,0,-t)$. For each input length $r>0$, introduce $t$ and enforce $21t=10r$. Beyond the final ring's $h_3$ vertex, continue along the positive $y$ axis in steps of $3/2$ at height $21/10$. At each new base $(0,y,21/10)$ attach a terminal $(x,y,21/10)$. Pin its last two coordinates and impose perpendicularity to $P_t$ at the origin. Then
\[
                 x=(21/10)t=r.
\]
The pendant's length is exactly $r$. The [marker generator](../../../../tools/ring_design_length.py) lists its endpoints under **parameters** in binding order. Each pair contributes a shared [lengthF](../../../../TetraStereo/Combinatorics/UniversalDesignSpatial.lean) equation in addition to the emitted rows. An open positive bond row alone does not fix its value.

The bases and terminals have fresh, increasing $y$ values beyond the preceding rings. The connector at $h_3$ meets the ring only there. The positive pendants lie on parallel rays at distinct heights along the $y$ axis. Thus the bonds have no unintended intersections. The minimum distance between distinct sites is $\min(1,\min_i r_i)$ for a nonempty list. The bond-bearing graph stays connected with maximum degree three. Additional observation sites are outside that graph.

**Sufficiency.** Given a desired region $S$, write its complement in the positive orthant as $\exists y\,p(r,y)=0$. The conversion uses the residuals in the [complexity proof](design-corner.md). Use one binary readout $t$ with $+1$ for Z and $-1$ for E. Impose
\[
                         (1-t)p(r,y)=0.
\]
Z is always available. E is available exactly outside $S$. Thus the exact language $\{\mathrm Z\}$ has region $S$. Only the marker bindings use the external parameters. All the computation occurs in the geometric constraints. The [readout](../../../../TetraStereo/Combinatorics/UniversalDesignReadout.lean) and [selector](../../../../TetraStereo/Combinatorics/UniversalDesignAlternation.lean) lemmas check the coordinate and sign identities.

**Simultaneous version.** For $m$ readings and each $b\in\{-1,1\}^m$, choose a desired admission set represented by $\exists y_b\,p_b(r,y_b)=0$. Use independent private blocks and one shared equation
\[
      \sum_b\left(\prod_{j=1}^m(1+b_j t_j)\right)p_b(r,y_b)=0.
\]
At any reading exactly one term survives with coefficient $2^m$. This specifies the complete parameter-to-language map, including the empty language. Size is polynomial in the **explicit** list of regions. The list itself can have exponential size in $m$. As a small example the connected three-ring replay realizes exactly EEZ, EZE, ZEE and ZZZ, with all four possibilities at every pair.

In particular, a positive scalar is uniquely specifiable exactly when it is algebraic. Necessity follows from algebraic selection. For sufficiency, isolate one real root of an integer polynomial by a rational interval and apply the construction. The [six-site fan](design-irrational.md) shows the phenomenon already with distances, strict bend cutoffs and ordered hands. Two exclusions and one admission force $r=1/\sqrt3$. With nonemptiness promised, the two exclusions suffice. The fan has no angular computing apparatus.

## 3. What changes when a word is forbidden?

One drawing with the auxiliary observations is $\exists\mathbb R$-complete by the [angular construction](design-angles.md). A design with only required words still has one existential block. With forbidden words, move all positive drawings into that block with the design, then universally rule out every negative candidate. This gives the $\exists\forall\mathbb R$ upper bound for explicit tables. All geometric tests have polynomial-size descriptions.

For the converse take $\exists x\,\forall y\,\varphi(x,y)$ and write $\neg\varphi(x,y)$ as $\exists z\,p(x,y,z)=0$. Each outer real is represented by one ordinary length $1<r<2$ under $x(r-1)(2-r)=2r-3$. The value $x=1/(2-r)-1/(r-1)$ is uniquely fixed by that length and ranges over the real line. The one-ring selector then admits E exactly when some $y,z$ give a counterexample, while Z remains feasible. This proves hardness with a single exact two-entry table. The [compiler](../../../../tools/ring_design_forall.py) takes the normalized polynomial circuit as input. [Alternation.online](../../../../TetraStereo/Combinatorics/UniversalDesignAlternation.lean) proves the formula-level quantifier equivalence and connects it to a bit evaluator.

Allowing every length to vary independently in a closed box changes the decision again. The [corner construction and proof](design-corner.md) gives the matching $\exists\forall\exists\mathbb R$ classification even for one required Z. It also distinguishes a known limiting radius from feasibility at that radius. For the complexity conventions see [Schaefer and Štefankovič](https://arxiv.org/abs/2210.00571). These are completeness results under reductions, without a claim that the hierarchy is strict.

## 4. Output precision and the optimum

For $k\ge1$, set $n=2^k$. Repeated squaring takes $k$ gates. In a one-length family, require $(r^n-2)^2+1+t>0$. Every positive $r$ admits Z. E is absent exactly at the positive root $\alpha$ of $X^n-2$. The [length replay](../../../../validation/check_ring_design_length.py) uses rational samples and a companion target 4. The [radical replay](../../../../validation/check_ring_design_radical.py) checks the actual target-2 boundary at $k=1$ and both sides at distance $10^{-60}$. The 873 free rows include a single failed strict inequality for the E candidate at $\sqrt2$. The other candidate succeeds there. Gate rigidity justifies the universal exclusion.

The root has degree $n$. For a purely rational example replace the residual $r^n-2$ by $2^n(r-1)-1$. The forced fraction is $1+2^{-n}$, whose reduced denominator requires $n+1$ bits. Both proofs are in [Readout](../../../../TetraStereo/Combinatorics/UniversalDesignReadout.lean). These are lower bounds for dense minimum-polynomial output and ordinary reduced fractions respectively. Sparse descriptions and repeated-squaring circuits can remain short.

For a design with tolerance, impose $r\ge1$ and test
\[
                     (r-1)^n+2\cdot2^n\,t>0.
\]
The Z-only region is $[1,1+2\alpha]$. Replacing the test by $\ge0$ admits E at equality and removes the right endpoint. In the closed case the largest safe radius is $\alpha$, attained only at $1+\alpha$. Both numbers have degree $2^k$. In the half-open case the same supremum is never attained. In either case a rational center exists precisely at smaller nonnegative radii. [Proof](../../../../TetraStereo/Combinatorics/UniversalDesignOptimum.lean) · [Generator](../../../../tools/ring_design_tolerance.py) · [216 checks](../../../../validation/check_ring_design_tolerance.py)

In general, [Tolerance](../../../../TetraStereo/Combinatorics/UniversalDesignTolerance.lean) computes the **first failure** set of radii. It is empty, $[\rho,\infty)$ or $(\rho,\infty)$, with an algebraic endpoint when present. Inclusion of $\rho$ in this set means **no** center works at $\rho$. At any strictly smaller nonnegative radius than a successful one, moving each center coordinate to a nearby rational value preserves success. This follows from the triangle inequality. It is compatible with the [single missing point](design-corner.md), where testing rational actual lengths misses the sole failure of a rationally centered box.

## 5. What noisy measurements determine

Suppose a finite collection of sensors measures polynomial functions of the shared design. Channel $i$ has error bound $\rho |w_i|$ and up to $t$ channels can be arbitrarily wrong. Two proposed explanations may use different failed channels. For each full language take its projected region and form the set of reports it can explain.

Join labels that can explain the same report. A statistic of the labels has a guaranteed decoder exactly when it is constant along every edge, hence on every connected component. Necessity follows by evaluating the decoder on a common report. For sufficiency, choose any explaining label, returning no answer if none exists. All choices have the same statistic. The component itself is the finest recoverable statistic on possible labels. Unattainable labels are isolated and never explain a report. Signals $0,2,4$ with unit error give a simple example. The first and last share no report, yet both must have the same answer through the middle signal.

[Languages](../../../../TetraStereo/Combinatorics/UniversalDesignLanguages.lean) binds this account to complete spatial tables. [Classes](../../../../TetraStereo/Combinatorics/UniversalDesignClasses.lean) computes exact merger thresholds via finite paths, including whether the endpoint itself merges. The list of intermediate labels must cover all labels for the full component interpretation. No efficient bound on expanding all paths is claimed.

For continuous sensors with strictly positive widths on a compact domain, a uniformly positive decoding radius exists exactly when the answer is locally constant and unlike answers are already distinguishable with the same channel-failure budget at radius zero. This follows from [Stability.positive_iff](../../../../TetraStereo/Combinatorics/UniversalDesignContinuity.lean). On a connected domain a nonconstant answer cannot have a uniformly positive decoding radius.

## 6. Evidence and limits

The [combined Lean target](../../../../TetraStereo/Combinatorics/UniversalDesignResults.lean) includes 22 new modules and 162 kernel-authority checks counting repeats. The common-design algorithm, witness extraction, sensor equivalences, box reduction and the indicated scalar and local geometric identities are checked. The proof of assembling an arbitrary circuit into a scene, the complexity reductions as finite encodings and the correspondence of Python emission to Lean syntax are written arguments. Exact candidate replays check instances separately. They do not run full real quantifier elimination on the large generated scenes.

The arithmetic meters account for [spatial synthesis](../../../../TetraStereo/Combinatorics/UniversalDesignSpatial.lean), [drawing retrieval](../../../../TetraStereo/Combinatorics/UniversalDesignRecord.lean), and [failure classification from a family of formulas](../../../../TetraStereo/Combinatorics/UniversalDesignToleranceMeter.lean). A separate [online decision](../../../../TetraStereo/Combinatorics/UniversalDesignBits.lean) precompiles a fixed family for all ternary tables. At canonical entries $-1,0,1$ its exact gate count depends only on that program and is bounded by $2000((\max(1,L)+2)N)^2$ for projected literal width $L$ and formula size $N$. This starts with the encoded bits. Projection may greatly enlarge the program. An end-to-end bit bound including projection, all data conversions and witness output remains open.

The graph-independent criterion concerns finite rational semialgebraic observations. The construction permits nonbonded auxiliary sites and arbitrarily many observations involving one center. It supplies no method to derive a complete physical constraint set from connectivity, predict a lifetime, assign every priority ligand or certify universal IUPAC naming.
