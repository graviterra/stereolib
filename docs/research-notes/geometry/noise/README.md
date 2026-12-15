# Every positive triple fits an ideal six-ring. Why can the fit miss the chair?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-noise.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalNoiseResults.lean)

A chair and a planar hexagon can have the same three opposite squared distances. If the readings differ, they fix all fifteen pair distances in this family. The result assumes labelled equilateral, equiangular six-rings with bond angles above 60°.

**Companion notes**

- [How much must two observers remember about one ring?](noisy-cuts.md)

TetraStereo research note · 15 December 2026

[Lean entry point](../../../../TetraStereo/Combinatorics/UniversalNoiseResults.lean) · [Messages across a noisy cut](noisy-cuts.md) · [Run the inverse](../../../../tools/ring_chord_inverse.py) · [Reproduction package](replay.md)

An ideal tetrahedral chair with squared edge length 12 has three opposite squared distances of 44. A plane regular hexagon with squared edge length 11 has **the same readings**. One might expect a tiny perturbation of the readings to pick a nearby chair. It always picks a ring approaching the planar calibration, whichever direction the perturbation takes.

We prove three facts for labelled equilateral, equiangular six-rings with bond angles above 60°.

1. **Every positive triple of opposite squared distances is possible.** When the readings are not all equal they determine all fifteen pair distances uniquely. A signed volume of four specified sites resolves the remaining reflection choice.
2. **Exact agreement with these three measurements provides no model check** when the common edge length and angle are free. The solution for nearly equal data can give a poor estimate of both. Two numerical chair controls illustrate an angle error greater than eight degrees.
3. **One independent scale measurement resolves the singularity.** With bounded uncertainty in the squared bond length and opposite squared distances, we give the best possible uniform error in the cosine parameter. A separate theorem treats arbitrary finite networks of explicit stereochemical constraints and faulty observations.

## Model and earlier work

Label the vertices cyclically from 0 to 5. Let $s>0$ be the common **squared** edge length. Every two-step squared distance is $sq$, so the angle $\theta$ between outgoing bonds satisfies $\cos\theta=1-q/2$. We assume $q>1$. The geometry forces $q\le3$. Write $v=(A,B,C)$ for the squared distances on pairs 03, 14 and 25. All lengths use one common unit.

The distinction between rigid and flexible forms of the cyclohexane skeleton is classical. See [Lauwerier, *A note on flexible hexagons*](https://ir.cwi.nl/pub/7812/7812D.pdf) and [O’Hara, *The configuration space of equilateral and equiangular hexagons*](https://doi.org/10.18910/25093). The closest comparison is [Siegerist and Wirth, *Diagonals of regular spatial hexagons determined by distance geometry*, Theorem 3](https://www.regular-spatial-hexagons.ch/wp-content/uploads/2023/03/Diagonals-of-hexagons-%C2%A9-2020.pdf#page=5). They classify diagonal quadruples at unit edge length, give the rigid and flexible branches and identify the extreme individual diagonals. Their $q$ is a length, equal to $\sqrt q$ in our notation. They study nonplanar hexagons and also treat angles below our cutoff.

Our question lets the edge length vary and asks for the full inverse of the **three raw readings**, including the planar limit, error bounds and the information needed to compare two observations. We make no priority claim. Chair, boat and twist refer to ideal carbon skeletons in the sense of the [IUPAC terminology](https://goldbook.iupac.org/terms/view/C00964). The formal predicate for the central family says the three opposite midpoints coincide. The flexible family here denotes its complement within the stated model.

## Inverting the three readings

Put $S=A+B+C$, $P=AB+BC+CA$ and
\[
 \Delta=\sqrt{\tfrac12((A-B)^2+(B-C)^2+(C-A)^2)},\qquad
 D=(S+\Delta)/3.
\]
Let $T$ be the unique positive solution of
\[
 T^2(S+2T)=ABC.
\]
Then a fit is
\[
 \boxed{s=(D-T)/2,\qquad q=(D+T)/(D-T).}
\]

For nonconstant data this is the only parameter pair. For $A=B=C=c$ the full answer is $1<q\le3$ with $s=c/(q+1)$. The displayed formula selects $q=3$ on this ray. See the [scalar proof](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseScalar.lean), [existence theorem](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseFit.lean) and [uniqueness and constant case](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseUnique.lean).

### Why these two equations suffice

Orient each opposite chord from its odd endpoint to its even endpoint. Let $U_i$ be the three chord vectors and $M_i$ the **doubled** midpoints. With $D=s(q+1)$, $T=s(q-1)$, expansion of the twelve local distances gives
\[
 \|U_i\|^2=v_i,\quad U_i\cdot U_j=-T,\quad
 \|M_i-M_j\|^2=2D-v_i-v_j\quad(i\ne j).
\]
Each midpoint difference is perpendicular to all three chord vectors. The chord space has dimension at least two because three nonzero collinear vectors cannot have all mutual dot products negative. Thus the midpoints lie on a line, allowing coincidences. If two midpoints differ, the chord space is exactly two-dimensional. See [frame identities](../../../../TetraStereo/Combinatorics/UniversalNoiseHexVectors.lean) and [rank split](../../../../TetraStereo/Combinatorics/UniversalNoiseHexFrame.lean).

Set $a=D-A$, $b=D-B$, $c=D-C$. The squared midpoint separations are $b+c,c+a,a+b$. Zero triangle area gives
\[
 ab+bc+ca=0,\qquad 3D^2-2SD+P=0.
\]
Nonnegative pair sums select $3D-S\ge0$. This forces the displayed upper root. Conversely that root always gives nonnegative pair sums, since $a+b+c\ge0$ and $(a+b+c)^2=a^2+b^2+c^2$. If all midpoints coincide then $A=B=C=D$. Otherwise the chord Gram determinant vanishes, giving the cubic for $T$.

For sufficiency the cubic left side is strictly increasing on the positive axis. At $S/6$ it equals $(S/3)^3\ge ABC$. Hence $0<T\le S/6\le D/2$, giving $s>0$ and $1<q\le3$. Also $AB>T^2$ by the cubic and positivity, and likewise for the other pairs. Factor the chord Gram matrix in a plane using the first two vectors as pivots. Place the doubled midpoints along its normal with the specified separations. Sites are $(M_i\pm U_i)/2$ with the signs alternating around the ring. The [coordinate construction](../../../../TetraStereo/Combinatorics/UniversalNoiseHexReconstruct.lean) includes a zero-separation case and the full central branch. The [clearance proof](../../../../TetraStereo/Combinatorics/UniversalNoiseHexClearance.lean) bounds every pair of nonincident straight bonds below by $\sqrt{s}\min(1,q-1)$ in distance. This bound is sharp over conformations. Atomic radii are absent.

Knowing $s,q,v$ supplies every pair distance. The [isometry theorem](../../../../TetraStereo/Combinatorics/UniversalNoiseHexRigid.lean) allows reflections. To distinguish proper motions, take any longest opposite chord and the four consecutive sites from its first to its second endpoint, using the same ordered labels in both realizations. For the chord normalized to squared length $x=v_i/s$, the determinant $V$ of the three displacement vectors in unit-edge coordinates satisfies
\[
 4 V^2=(x-(q-1)^2)(1+2q-x).
\]
Every $x$ is at least $(q-1)^2$ and strictly below $1+2q$. The maximum is strictly above the lower bound for nonconstant data. Thus even in a tie the chosen quartet gives a [nonzero orientation test](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseHand.lean). The labels matter. A reflection followed by a permitted relabelling may identify the two signs. The test makes no assignment of CIP priorities.

## The singularity and its repair

Let $d=\max_i v_i-\min_i v_i$. For each **nonconstant** triple and every $i$,
\[
 (3-q)v_i\le2d,\qquad |4s-v_i|\le(1+1/q)d\le2d .
\]
Both uniform constants 2 are optimal. The boat at $s=1$ has readings $(q+1,q+1,(q-1)^2)$ and forces both as $q\downarrow1$. When $v\to(c,c,c)$ with $c>0$, the inequalities force $q\to3$ and $s\to c/4$. Every continuous exact selection at that point must choose these values. A selection which reproduces a nonplanar chair at that point is discontinuous there. [Limit and sharpness proofs](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseLimit.lean)

The scalar $D$ survives the loss of identifiability. It is nondecreasing in each argument and $D(v+h\mathbf1)=D(v)+h$. For instance, the first property follows by comparing the two square roots after increasing one argument and using $2\Delta\ge |2A-B-C|$. Consequently
\[
 |D(w)-D(v)|\le\|w-v\|_\infty.
\]
With $s$ known, $\widehat q=D(w)/s-1$ is exact on noiseless data, with sharp error bound $r/s$ for $\|w-v\|_\infty\le r$. [Stability proof](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseStable.lean)

### Minimax estimation with uncertain bond length

If $0<l\le s\le u$ and $r\ge0$, the smallest possible uniform absolute error in $q$ over **all** these rings is
\[
 \boxed{B=\min\{1,\ (r+2(u-l))/u\}.}
\]
Use the constant estimate 2 when $B=1$. Otherwise use $(D(w)+2(u-l))/u-1$. Its error times $u$ equals
\[
 D(w)-D(v)+2(u-l)-(u-s)(q+1).
\]
The last two terms together range between $-2(u-l)$ and $2(u-l)$. This estimates a real scalar. It does not promise that an arbitrary noisy report is realizable.

For the lower bound take any $0<d<B$. Compare a central ring at $(s,q)=(u,3-2d)$ with another at $(\max\{l,u(1-d/2)\},3)$. Their constant readings differ by at most $2r$, hence the midpoint report is possible for both. Their $q$ values differ by $2d$. Any estimator makes error at least $d$ on one. Let $d$ approach $B$. This uses central rings and allows the planar endpoint. The loss is measured in $q$, with cosine error half as large. [Minimax theorem](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseMinimax.lean)

## When can noisy readings tell the two families apart?

Return to $s=1$ and fixed $1<q<3$. Errors apply to **squared** distances. Put
\[
 W=q(3-q),\quad k=\sqrt{12q-3q^2}-q,\quad
 R=\frac{q+1+k/2}{q+1-k}.
\]
The central profile is constant at $q+1$. The following thresholds hold against the entire noncentral family. The boundary itself always permits an ambiguous report.

| Error model | A correct decision on every report is possible exactly when | First collision |
|---|---|---|
| Additive error at most $r$ in each channel | $r<k/2$ | Twist |
| Same errors and an unknown common offset | $r<W/4$ | Boat |
| Unknown positive gain, each scaled reading multiplied by a factor in $[1,h]$ | $h^2<R$ | Twist |
| One arbitrary outlier in three, even at zero additive error | Never | Boat |

The [exact witnesses](../../../../TetraStereo/Combinatorics/UniversalNoiseHexCases.lean) have deficits $q+1-v_i$ equal up to order to $(-k/2,k,k)$ for the twist and $(0,0,W)$ for the boat. To see why the bounds are global, sort the deficits $a\le b\le c$. In addition to $ab+bc+ca=0$, the determinant gives $4qW=4q(a+b+c)+abc$. Elimination yields
\[
 4qW=4qc+(4q-c^2)(a+b),\qquad
 (c-a)(c-b)=c(c-2(a+b)).
\]
In particular $c>0$, $b\ge0$, $2(a+b)\le c$. If $c\le k<2$ then $4qW\le6qc-c^3/2$. The right side increases up to $k$ and equals $4qW$ there, forcing equality and the twist. Also $2a+b\le0$ follows by multiplying by $b+c$. Thus $W\le c-a$ with equality at the boat. The [ordered bounds](../../../../TetraStereo/Combinatorics/UniversalNoiseHexEnvelope.lean) and [ratio comparison](../../../../TetraStereo/Combinatorics/UniversalNoiseHexRatio.lean) give $\max v_i/\min v_i\ge R$ with equality at the twist.

Two explanations of a common report can differ by $2r$ per coordinate. Fitting a common offset to a profile halves its range in the maximum norm. An unknown gain is determined separately in each explanation, so the allowed ratio expands by $h^2$. This gives the [additive](../../../../TetraStereo/Combinatorics/UniversalNoiseHexRadius.lean) and [multiplicative](../../../../TetraStereo/Combinatorics/UniversalNoiseHexScale.lean) results. Since $R$ decreases with $q$, the gain result still holds for independent unknown angle parameters in $(1,q_{\max}]$ using $R(q_{\max})$, provided $q_{\max}<3$.

At the tetrahedral angle $q=8/3$ the additive limits are approximately 0.299660 and exactly $2/9$. For symmetric relative error $\epsilon$ the factor $h=(1+\epsilon)/(1-\epsilon)$ gives the strict limit $\epsilon<(\sqrt R-1)/(\sqrt R+1)$, approximately **6.41685%**. These limits have different units and calibration assumptions.

## Beyond a single ring

For two hypotheses let $a$ and $b$ range over polynomial readings of their respective spatial realizations. Channel $i$ has half-width $r|w_i|$. Each explanation may ignore at most $t$ readings. There is a common report precisely when there is a pair $a,b$ for which
\[
 \#\{i:|a_i-b_i|>2r|w_i|\}\le 2t .
\]
Indeed every incompatible coordinate must be an outlier for one hypothesis. Conversely split those coordinates into two permitted error sets, use the other hypothesis on each, and take interval midpoints elsewhere. This is an [exact two-sided test](../../../../TetraStereo/Combinatorics/UniversalNoiseReadings.lean). All retained readings of **one** hypothesis must come from **one** structure.

For positive profiles with independent gains and factor $h$, remove at most $2t$ channels so that all remaining ratios $b_i/a_i$ lie in one closed interval $[z,h^2z]$. This is equivalent to covering every pair that violates the cross-product inequalities. The smallest retained ratio supplies $z$. The [window theorem](../../../../TetraStereo/Combinatorics/UniversalNoiseScaleFaults.lean) also treats an empty remainder. With at most $2t+1$ positive channels, every pair of profiles can collide.

The [spatial compiler](../../../../TetraStereo/Combinatorics/UniversalNoiseStereo.lean) handles arbitrary finite patterns of shared sites and rings within its constraint language. It uses an injective placement and explicit bonds, nonbonds, dot products, angle bands, handedness, ordered alkene conditions and segment exclusions. For two such lists and polynomial sensors it constructs two report tests, evaluates rational batches in order, and computes the first additive ambiguity threshold over real reports. Both flags can be true, or both false. A finite threshold includes whether equality is ambiguous. The empty case has its own tag. The [six-ring specialization](../../../../TetraStereo/Combinatorics/UniversalNoiseHexModel.lean) proves the generic algebraic output agrees with the closed form. The separate [cut analysis](noisy-cuts.md) counts the distinct messages needed when the two sides share a sign-error budget.

The [metered inverse](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseMeter.lean) builds two exact algebraic codes for rational positive inputs in **64** eager arithmetic RAM steps. It records coefficients and the index among distinct real roots of $3X^2-2SX+P$ and $2X^3+SX^2-ABC$, including repeated roots. The [fixed-parameter tests](../../../../TetraStereo/Combinatorics/UniversalNoiseHexFast.lean) take 227 steps for exact feasibility and 11, 9 and 29 for the three error thresholds respectively. These costs charge rational operations at unit cost. They exclude bit complexity, approximation of algebraic roots and coordinate rendering. The general query and batch costs include preparation of the spatial constraints, elimination and eager report evaluation with the sensor expressions supplied. They are input-dependent. Midrange fault budgets can still expand combinatorially. We did not run general quantifier elimination on the full six-ring instance.

## Numerical challenge with twelve held-out distances

The [coordinate replay](../../../../tools/ring_chair_audit.py) checked 4,016 frames over eight angle parameters. The largest absolute residual across all fifteen squared distances was $8.91\times10^{-85}$ in Decimal arithmetic. Separate [inverse tests](../../../../validation/test_ring_chord_inverse.py) check the signs at rational root brackets on 220 sorted positive integer triples. The example panel replays 37 distinct permutations, including almost equal data and length scales many orders of magnitude apart. Sampling checks implementations. The statements for all positive real triples come from the proofs.

For four numerical controls we initialized cyclohexane at 1.54 Å with explicit hydrogens and relaxed it without geometric constraints using RDKit 2025.09.6. The seed labels describe the initial structures. All four optimizations returned status zero. Only the three carbon chord squares entered the free inverse. We compared its prediction with the six bonds and six two-step distances outside that fit. A separate estimate used the mean of the six squared bond lengths for $s$ and returned $D/s-1$. Its input therefore includes six more distances.

| Force field and seed | Free fit angle | Angle range in relaxed coordinates | Largest angle error, free fit | Largest angle error, RMS calibration | Largest bond error, free fit |
|---|---:|---:|---:|---:|---:|
| MMFF94 chair | 119.999998° | 111.636061–111.636071° | 8.364° | 0.000008° | 0.05095 Å |
| UFF chair | 119.999998° | 111.030362–111.030366° | 8.970° | 0.000004° | 0.05512 Å |
| MMFF94 twist | 113.674° | 111.873–113.598° | 1.802° | 2.373° | 0.01847 Å |
| UFF twist | 113.621° | 111.695–113.506° | 1.925° | 2.514° | 0.02073 Å |

The MMFF94 chair readings differ by less than $4\times10^{-7}$ Å². Taking those differences literally fixes the free fit near 120°. Substituting independent scale information almost removes the discrepancy for the chair seeds and **increases** the largest discrepancy for the twist seeds. The latter have unequal bonds and angles. Using each of their six bonds in turn as the length unit even puts two normalized gap scores below the tetrahedral midpoint and four above, in both force fields. The raw ratios of 1.16142 and 1.16296 fall below the ideal noncentral minimum of 1.29308 at that fixed angle. These four sensitivity controls cannot establish experimental accuracy, thermodynamic stability or the identity of a relaxed conformation.

### Replay

Run from the project root. The first three commands use the Python standard library. The final pipeline also needs RDKit.

```sh
python3 -B tools/ring_chair_audit.py --steps 500
python3 -B tools/ring_chord_inverse.py --abc 3 1 2 --points
python3 -B validation/test_ring_chord_inverse.py
python3 -B tools/ring_chair_audit.py --rdkit --q 8/3 | python3 -B tools/ring_chord_inverse.py --chair-report -
```

The [package](replay.md) includes the force-field coordinates, so the held-out comparison can also be replayed without RDKit. The Lean results do not certify the Python interpreter, optimizer, numerical coordinates or an energy model. Independently varying edge lengths and angles require more constraints. An arbitrary ring graph can be supplied to the general spatial compiler, but the adequacy of its geometric assumptions and the assignment of chemical priorities remain separate questions.
