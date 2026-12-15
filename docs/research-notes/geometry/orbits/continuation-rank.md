# How much of a ring must the other arm remember?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-orbits.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalOrbitResults.lean)

TetraStereo research note · 15 December 2026

[Main theorem](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorSummary.lean) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalOrbitResults.lean) · [Shape and handedness](README.md) · [Reproduction package](replay.md)

A ring can have just **two chiral path components** and require **continuum many distinct messages** to decide exact closure. The obstruction already occurs on one contractible branch within a single hand. Every nonadjacent pair of edges stays a positive distance apart. Neither a tangle nor a change of handedness is needed.

Consider two people who each know the placement of one arm of a ring. They know the central frame and an allowed interval for the squared distance between the two free ends. One person must describe their arm well enough for the other to decide closure for *any* position of the second arm. How many different descriptions must exist?

A second question asks how many kinds of evidence can certify a particular answer. A certificate of type $t$ permits one set $A_t$ of first-arm positions and one set $B_t$ of second-arm positions. Each person checks only their own input. Such a certificate accepts a **rectangle** $A_t\times B_t$. Any number of certificates can apply to one input. No definability or computability restriction on their sides is needed for the lower bounds.

The answers behave differently. Write $\mathfrak c$ for the cardinality of the real numbers and $\aleph_0$ for countable infinity. Use rational squared lengths $1\le a<b<2$. Fix both arms' coordinates as specified below.

| Allowed squared length | Distinct one-way messages | Row rank over any field | Minimum rectangles for yes | Minimum rectangles for no |
|---|---:|---:|---:|---:|
| $(a,b)$ | $\mathfrak c$ | $\mathfrak c$ | $\aleph_0$ | $\mathfrak c$ |
| $[a,b]$ | $\mathfrak c$ | $\mathfrak c$ | $\mathfrak c$ | $\aleph_0$ |
| $[a,b)$ or $(a,b]$ | $\mathfrak c$ | $\mathfrak c$ | $\mathfrak c$ | $\mathfrak c$ |

Here a message is a value, with no bound on its precision. A single real can encode a continuum of messages. The counts concern pointwise exact answers, including the boundary. The positive-width result allows arbitrarily small $b-a$. A requirement to return “unresolved” within a guard band would change the problem.

## The five-site geometry

Use the cycle $O,P,T,U,Q,O$ and choose the proper-motion frame
\[
 O=0,\quad P=(1,0,0),\quad Q=(0,1,0),\quad
 T=(1,y,z),\quad U=(x,1,w).
\]
The four bonds other than $TU$ have length one. The angles at $O,P,Q$ are right angles. Choose
\[
 (x,w)=H(u),\quad(y,z)=H(v),\qquad
 H(t)=\left(\frac{1-t^2}{1+t^2},\frac{2t}{1+t^2}\right).
\]
The first person supplies $0\le u\le 1/2$. The second supplies any real $v$, with the test rejecting $v\notin(-1,0)$. These are restrictions of this experiment. The squared length $s=\|T-U\|^2$ satisfies
\[
 F_k(u,v)=(1+u^2)(1+v^2)(s-k)
 =(8-k)u^2v^2+(4-k)(u^2+v^2)-8uv-k.
\]

For $1\le k<2$, $F_k(u,-1)>0$ and $F_k(u,0)<0$. On the negative arm it decreases strictly with $v$ and increases strictly with $u$. The unique negative root is
\[
 v_k(u)=\frac{4u-\sqrt{16u^2-A C}}{A},
 \qquad A=(8-k)u^2+4-k,\quad C=(4-k)u^2-k .
\]
It lies in $(-1,0)$. The inverse of $H$ on these arms is $(x,w)\mapsto w/(1+x)$. Consequently each allowed set $J\subseteq[1,2)$ gives a [homeomorphism](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorPentagonStrip.lean) between the normalized branch and $[0,1/2]\times J$ using $(u,s)$ as coordinates. This includes a singleton $J$. Every nonempty interval gives a contractible set of [actual normalized placements](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorBranch.lean). This statement keeps the labels and frame fixed.

With the reversal of the cycle allowed for shape comparison, the signed volume difference $\Delta=z-w$ is invariant under the exchange and proper motions. It changes sign on reflection. Here $z<0\le w$, so every accepted placement is chiral with the same sign. All distinct vertices are at least one unit apart. For nonincident segments of squared lengths $L_1,L_2$, expanding the squared distance between interpolated points gives the lower bound $1-(L_1+L_2)/4$. At most one segment can be the variable edge. The [checked squared gap](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorSpatial.lean) is therefore at least $(3-s)/4>1/4$. At $s=1$ it is at least $1/2$. Unit closure also satisfies the full original eight-constraint ring predicate, including injectivity.

## The moving endpoint

At unit closure every prefix has one negative completion. If $i<j$ then $F_1(j,v_1(i))>0$. Thus the completion of $i$ fails for $j$. In fact the same argument at $b$ separates every pair for a closed band. This gives an injection of a real interval into the required states. Transmitting $u$ attains the bound.

For positive width the distinction persists even if the right arm can supply **only rational probes**. In any finite collection of distinct prefixes take its least member $i$. Start at $v_b(i)$ and move slightly toward zero. Prefix $i$ now lies strictly inside the band. All larger sampled prefixes still exceed $b$, by continuity and finiteness. Some open interval of probes has exactly these properties, so any dense probe set suffices. Evaluate a putative finite linear dependence of the row indicators on this probe for the least prefix with nonzero coefficient. Only that coefficient survives. The argument works over every field, and for any convention at either endpoint. See [dense separation and independence](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorPentagonDense.lean).

At **zero width** and unit length the result on rational probes changes. Each row becomes empty or a singleton. Every rational $v$ between $-1/2$ and $-1/4$ occurs by the intermediate value theorem in $u$. The [row rank is exactly $\aleph_0$](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorPentagonRational.lean). Over real probes it remains $\mathfrak c$. In all rational-probe statements the left input is real. Rank means the algebraic dimension of the span of the row functions, using finite linear combinations. With only countably many columns the column span has at most countable dimension.

## Why endpoints control certificates

For strict acceptance every right section is open. Index a cover by a countable base of open intervals $B$. The associated left set is all $u$ whose entire section contains $B$. Every accepted pair is covered. The [same proof](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorOpen.lean) works in any second-countable right space. Closed rejection has a similar cover, with one further rectangle for inputs outside the negative arm. A finite collection of $n$ rectangles could give at most $2^n$ distinct rows since each prefix specifies a subset of certificates. This proves the countable lower bound too.

On a short interval of prefixes put one point $(i,v_b(i))$ on the upper boundary. For $i<j$ the two crossed corners satisfy
\[
 a<s(i,v_b(j))<b<s(j,v_b(i)).
\]
For the first inequality one can choose a fixed interior probe at $u=0$. It remains interior for all sufficiently small $u$. The upper roots stay to its left. Monotonicity gives the other inequalities. Any rectangle containing two of the boundary points contains both crossed corners. They have opposite answers, so a rectangle giving one answer can contain at most one boundary point. Including $b$ makes acceptance expensive. Excluding $b$ makes rejection expensive. The [analogous argument at the lower endpoint](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorHalfOpen.lean) reverses the crossed corners and gives the two half-open cases.

[The two-sided theorem](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorReject.lean) goes further. It allows any relation containing the strict interior on the negative arm and implying $s\le b$. Even if boundary answers vary along the curve, any cover of **all pairs** by rectangles giving definite answers has at least $\mathfrak c$ members. Singleton-left rectangles for each answer suffice. This also rules out exact deterministic two-party protocols with only countably many finite transcripts in the usual private-input model. For a fixed transcript each player's local tests depend only on its own input and the fixed earlier messages. Appending the answer bit therefore yields a rectangle of constant answer. This last protocol interpretation is a mathematical corollary outside the Lean model.

## What the tensor preprint contributes

[OpenAI, *Arithmetic tensor geometry*, Appendix A](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7041) relates cut ranks for finite abelian codes to an average over geometric cuts. For a code $C$ and a bipartition $S,T$ the rank is $|\pi_S C|\,|\pi_T C|/|C|$. Translation to an affine coset preserves it. The quotient interpretation has a history in [Forney and Trott's work on group codes](https://arxiv.org/abs/cs/0408038v1). We use the state-space observation at a single cut. The preprint's wire bound, simultaneous Euclidean and divisibility errors, and Gaussian integration are separate from bond tolerances.

There is an elementary reason the code formula works. Distinct nonempty rows are disjoint. Factoring the incidence matrix through the distinct rows gives an upper bound on rank. Picking one accepted column in each gives an identity minor. We [proved this for any finite relation with that overlap property](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorRank.lean). For a consistent system of equal and opposite signs, one independent bit per connected component meeting both sides gives rank $2^b$ with $b$ such components. Inconsistency gives rank zero. This [application](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorSignsRank.lean) connects the tensor viewpoint to the signed graph used for handedness.

Two examples show what the scalar loses.

* In the earlier fixed-projection experiment on cyclododeca-1,5,9-triene, twenty registered poses gave the indexed words ZZZ, EEZ, EZE and ZEE. Compare that Boolean relation with the four odd words. At **every** nontrivial split the two relations have rank two over every field, and even the collection of nonempty right sections is identical. Yet they have no common word. The assignment of each prefix to its section is reversed. The [Lean parity proof](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorSignsParity.lean) concerns these abstract relations. The pose restriction is an input from the registered experiment, with no claim that chemistry forbids odd words.
* For $i\ne j$ on three labels, three nonempty sections overlap. There are three live messages, while the [rank](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorSignsField.lean) is three outside characteristic two and two in characteristic two.

## A general criterion for retaining a partial ring

Let $R(x,y)$ be any Boolean relation, and let $D$ be the domain of prefixes to consider. Define $C_x=\{y\mid R(x,y)\}$. It is safe to identify prefixes precisely when their $C_x$ agree. This follows by testing one $y$ in the symmetric difference if the sets differ. Conversely, a message naming $C_x$ answers every query by membership. Include the empty section if a dead prefix is admitted.

For arbitrary sets and any field $K$, let $m$ count the distinct sections and $r$ be the algebraic row rank. Then

\[
 r\le m,\qquad r<\aleph_0\ \Longrightarrow\ m\le 2^r,\qquad
 m\ge\aleph_0\ \Longrightarrow\ r=m.
\]

In finite dimension $r$, point evaluations span the dual since they separate functions. Choose a basis of $r$ evaluations. A Boolean function in that subspace is determined by just $r$ bits. In infinite dimension $r$, every vector belongs to the span of a finite subset of a basis. There are $r$ such subsets. Each span contains only finitely many Boolean vectors by the finite argument. Thus $m\le r$, giving equality. The [finite](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorFinite.lean) and [infinite](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorInfinite.lean) statements are kernel checked. The infinite result requires no disjointness hypothesis.

For finite Boolean formulas over rational polynomial tests in real variables, the following [program](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorProgram.lean) decides which case applies. Inputs can describe any finite pattern of shared atoms and edges. Intermediate coordinates can be eliminated existentially **after** all constraints on them are conjoined.

1. Compile the comparison $\neg\exists y\,(R(x,y)\mathbin{\mathrm{xor}}R(x',y))$. Its classes are exactly the sections.
2. Within each class choose one prefix, fixing coordinates successively. At a scalar step prefer the nonnegative part, reflecting when necessary. Use its minimum if attained. Otherwise take the midpoint between its infimum and the end of its initial open interval, truncating the interval to length one. Finite frontier supplies a nonzero interval. This [choice rule](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorPick.lean) depends only on the set of possibilities.
3. Get one algebraic point per path component of the chosen representatives. Delete those points and test for a remainder. If any remains, two distinct representatives in a component have a path along which some coordinate sweeps an interval. There are exactly $\mathfrak c$ classes.
4. Otherwise each representative yields a rational polynomial test on each side. The left tests partition $D$, and the right test selected by the unique left hit answers $R$ exactly. The number of pairs is minimal for a deterministic sender. An overlapping cover may be smaller. In the infinite case no finite overlapping cover exists.

This is related to the established finite-index test in [Veanes, Bjørner, Nachmanson and Bereg, *Monadic Decomposition*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cav14mondec.pdf#page=2), which includes decidability for real algebraic polynomial arithmetic. The development here checks the selected representatives, exact minimum, emitted table, [field-independent decision](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorDecision.lean), and construction cost together. It makes no historical priority claim. The arithmetic RAM charges syntax construction and exact arithmetic words. It excludes evaluating the emitted tests, bit growth, memory traffic, and preparing the chemical model.

## Two queries and a replay

[One checked example](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorMotion.lean) feeds the program two different questions about this five-site model. For a cut between full chiral poses of the reversal-marked ring, the relation asks whether a chiral path joins them. The program returns two states. For a cut between arms at unit closure on the negative branch, it returns the continuum case. These outputs follow by applying the program specification to proved geometry. We did not time a complete expansion of quantifier elimination on these examples.

The [finite replay](../../../../tools/ring_continuation_audit.py) constructs rational probes just inside the moving boundary. Run it with Python 3.10 or later.

```sh
python3 -B tools/ring_continuation_audit.py --size 8 --epsilon 1/100
python3 -B tools/ring_continuation_audit.py --size 16 --epsilon 1e-100
python3 -B validation/test_ring_continuation_audit.py
```

The matrices are unit upper triangular for either endpoint rule because the probes avoid equality. This checks the rank mechanism on finite samples. The continuum cover results depend on the treatment of equality and require the proofs above. In particular, a finite table of measured coordinates cannot establish them.

The chemistry question still requires a justified choice of physical constraints, observation precision and what a continuation may ask. Ring adjacency alone supplies none of these choices. The example is a five-site geometric model with right angles. It gives no prediction of a specific compound's stability, population or IUPAC name.
