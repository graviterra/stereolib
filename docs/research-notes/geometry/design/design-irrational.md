# Two forbidden hands fix an irrational bond length

[Geometry studies](../) · [Download the ZIP](../../packages/universal-design.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalDesignResults.lean)

**An inverse problem on a six-site spatial network** · TetraStereo · 15 December 2026

[Strict bend tests](../../../../TetraStereo/Combinatorics/UniversalDesignIrrationalBands.lean) · [Full table and inverse](../../../../TetraStereo/Combinatorics/UniversalDesignIrrational.lean) · [Minimum queries](../../../../TetraStereo/Combinatorics/UniversalDesignIrrationalProbes.lean) · [Signed-jump comparison, earlier ZIP](../../packages/universal-binary.zip)

A positive unknown bond length $r$ is shared across eight requests. Each request asks whether a labelled spatial drawing exists with a specified triple of handedness signs. The coordinates may change between requests. The known lengths and the two strict cosine cutoffs are rational.

**Result.** Exactly the words $+++$ and $---$ are feasible if and only if
\[
  r=\sqrt{1/3}.
\]
Three individual answers identify this value. If the table is known to be nonempty, the two exclusions $-++$ and $+-+$ suffice. Both query counts are sharp.

In the signed-jump model every realizable table admits integer jump magnitudes on the same graph. Here even rational ordinary lengths cannot reproduce the target table with the stated measurements fixed. The unknown **squared** length is rational. The result concerns one geometric family with exact input data.

## 1. Six labelled sites

The anchors $B,C,A$ form an equilateral triangle of side one. Each tip $X,Q,Y$ has unit distance to both $B$ and $C$. The remaining tip-to-anchor lengths are
\[
  AX=1,\qquad AQ=5/3,\qquad AY=r>0.
\]
All six sites must be distinct. One possible bond graph joins each of $A,B,C$ to each of $X,Q,Y$ and includes $AB$. The other two anchor distances are prescribed nonbonded measurements. This graph has maximum degree four, ten edges and cycle rank five. All the geometric calculations use the twelve prescribed distances regardless of those labels.

For a tip $P$ record the sign of the nonzero determinant
\[
 V_P=\det(C-B,A-B,P-B)=\det(C-P,B-P,A-P).
\]
The second form uses three incident arms at the tip. Words use the order $X,Q,Y$. Additionally require
\[
  D_X=\cos\angle XBY>0,\qquad
  D_Q=\cos\angle QBY>-40/81 .
\]
Both cosines are ordinary dot products of unit vectors. A test at equality fails.

## 2. Why the geometry reduces exactly to three signs

Put $s=r^2$ and $k_P=AP^2$, so the three values of $k$ are $1,25/9,s$. The anchors can be placed at
\[
 B=(-1/2,0,0),\quad C=(1/2,0,0),\quad A=(0,\sqrt3/2,0).
\]
The two unit distances place every tip on the same circle through $A$, perpendicular to $BC$ at its midpoint. Subtracting the squared-distance equations gives exactly
\[
 P=\left(0,\frac{\sqrt3}{2}-\frac{k_P}{\sqrt3},
       \ \varepsilon_P\sqrt{\frac{k_P(3-k_P)}{3}}\right),
 \qquad V_P^2=\frac{k_P(3-k_P)}4 .
\]
Here $\varepsilon_P$ is the requested sign. The hands are strict precisely when $0<s<3$. Tips collide precisely when both their $k$ values and their signs agree. No extra matching between independently realized triangles is assumed. These formulas put all three tips in the same frame.

For this drawing nonincident bonds of the stated graph are disjoint. The three chords from $A$ in the circle plane meet only at $A$. Each segment from $B$ or $C$ to a circle point has its interior in the corresponding open half-space. Segments from the same pole have distinct endpoints in the plane, so they meet only at the pole. This segment argument is on paper. Lean checks distinct sites, distances, strict signs and the two inner products via the [common fan construction](../../../../TetraStereo/Combinatorics/UniversalFlipFanExistence.lean) and [mixed determinant identity](../../../../TetraStereo/Combinatorics/UniversalContactIdentity.lean).

## 3. Two strict cuts with a shared endpoint

Substitute the positions or use the mixed determinant to obtain
\[
\begin{aligned}
  6D_X &= 3-s+8V_XV_Y,\\
  6(D_Q+40/81) &= (17+69s)/27+8V_QV_Y.
\end{aligned}
\]
The constant terms are positive on $0<s<3$. A match of signs therefore always passes the corresponding bend test. For opposite signs, strict positivity is equivalent to positivity of the difference of squares. The exact factorizations are
\[
\begin{aligned}
 (3-s)^2-(8V_XV_Y)^2&=(3-s)(3-9s),\\
 ((17+69s)/27)^2-(8V_QV_Y)^2&=(3s-1)(2187s-289)/729 .
\end{aligned}
\]

Thus the entire Boolean table follows from four tests.

| Test | Necessary and sufficient condition |
|---|---|
| Strict hands | $0<s<3$ |
| Distinctness | At $s=1$ require $X,Y$ opposite. At $s=25/9$ require $Q,Y$ opposite. |
| First bend | $X,Y$ equal in sign or $s<1/3$ |
| Second bend | $Q,Y$ equal in sign or $s<289/2187$ or $s>1/3$ |

All four must hold. In particular the second bend permits another interval of opposite hands at small $s$. Ignoring that interval would give an incorrect forward table.

At $s=1/3$ the squared differences both vanish for the opposite choices. The two uniform words pass with $D_X=8/9$ and $D_Q=0$, strictly inside their allowed ranges. They remain feasible throughout $0<s<3$ except at the two collisions, including intervals where additional words appear. Their feasibility by itself cannot identify the length.

## 4. Optimal identification by whole-word questions

If $+++$ is accepted, the two collisions are excluded. If $s<1/3$ the first bend permits $-++$. If $s>1/3$ the second permits $+-+$. Consequently the three answers yes, no, no for $+++$, $-++$, $+-+$ force $s=1/3$. Conversely the full table at that value gives exactly those answers.

Compare three rational alternatives against the target.

| Length | Words that change | Effect |
|---|---|---|
| $1/2$ | $-++$, $+--$ | Both become feasible |
| $2/3$ | $+-+$, $-+-$ | Both become feasible |
| $1$ | $+++$, $---$ | Both become infeasible |

At $r=1$ distinctness requires opposite signs for $X,Y$ while the first bend requires equal signs. The table is empty. The three sets of changed words are disjoint. Any two queries leave at least one alternative indistinguishable. This applies to adaptive queries by taking the two words asked along the target's own sequence of answers.

With a nonempty table promised, $s=1$ is impossible. The case $s=25/9$ still permits $+-+$. Thus the two exclusions suffice even without asking about $+++$. The first two alternatives in the table are nonempty and have disjoint changed words, proving the one-query lower bound. The [Lean proof](../../../../TetraStereo/Combinatorics/UniversalDesignIrrationalProbes.lean) quantifies over every pair or single word. The observation about adaptive strategies is a direct consequence.

## 5. Scope

The exact inverse uses infeasible requests at strict boundaries. An arbitrarily small change in $r$ can preserve every previously accepted word while adding others. A finite sample that simply failed to observe the extra words cannot justify either exclusion. The model supplies no estimate of experimental precision, chemical stability or ligand priority. The ordered determinant signs are geometric inputs. No claim of historical priority is made.
