# Every triangle agrees, but only one ring is chiral

[Geometry studies](../) · [Download the ZIP](../../packages/universal-modes.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalModeResults.lean)

TetraStereo research note · 15 December 2026

[Exact geometry](../../../../tools/ring_ideal_exchange_audit.py) · [Lean results](../../../../TetraStereo/Combinatorics/UniversalModeResults.lean) · [Realizability from averages](README.md) · [Reproduction package](replay.md)

Two ideal C₇₂H₁₄₄ rings give the same collection of 23,220 distances and the same collection of 1,656,360 unordered triangle shapes, including every hydrogen. One has a mirror plane. The other cannot be superposed on its reflection, even if every atom may exchange labels with every other atom. The discrepancy first appears when four sites are considered together.

This is a question about the information lost by **pooling**. A triangle records its three side lengths together. The collection forgets which vertices two triangles share. If the complete distance matrix is retained, its entries still have common indices, even when the correspondence with other structures is unknown.

## The finite family

We use a [previously defined ideal construction](universal-gauge-ideal.md). A cyclic backbone of 72 carbons has C–C length 1.54 Å. Each carbon carries two hydrogens at 1.09 Å. The four directions there have pairwise cosine $-1/3$. All carbons except the twelve at indices $6j+5$ are planar in the reference frame. Bit $j$ of an integer word from 0 through 4095 reflects that lifted carbon through the plane. Reconstruct the hydrogens from the two adjacent carbon directions. Each of the twelve cells starting at $6j+3$ has six carbons and their twelve hydrogens. Its two settings are reflections after exchange of paired hydrogen labels. Adjacent reference cells are related by a 30° turn. The [replay](../../../../tools/ring_triangle_audit.py) checks this action in an ordered real quadratic extension, using exact comparisons throughout.

The two words in the title are **107**, with lifts reversed at $0,1,3,5,6$, and **151**, with reversals at $0,1,2,4,7$. The reflection $j\mapsto6-j$ fixes the first word. No such reflection fixes the second. Both have weight five, excluding a complemented rotation as a symmetry. We show below why an arbitrary permutation of all 216 atoms cannot hide an additional symmetry.

These are fixed point sets. We have not established energy minima, lifetimes, synthetic accessibility or distinct isolable stereoisomers. The model has no experimental error distribution. For the additional examples 83 and 139, the minimum H–H distance for sites at least three bonds apart is about 1.94919 Å. The geometry includes close approaches. A threshold used to count paths below is a mathematical choice, with no interpretation as a chemical bond cutoff.

## Why triangles lose exactly the same information here

For a binary word $s$, let $H_a$ count origins $i$ with $s_i\ne s_{i+a}$. At offsets $0,a,b$ write $X=s_i\oplus s_{i+a}$ and $Y=s_i\oplus s_{i+b}$. Then
\[
 N_{11}=(H_a+H_b-H_{b-a})/2,\qquad
 N_{10}=H_a-N_{11},\qquad N_{01}=H_b-N_{11}.
\]
Subtract their sum from 12 for $N_{00}$. The identity follows because $X\oplus Y$ compares the other two cells.

For fixed atom roles and cell offsets, the three lengths depend only on $X,Y$ by rotation and simultaneous reflection. This handles repeated cells too. The lag counts therefore determine every pooled triangle count, including role-conditioned versions under the stated exchange convention. [Lean proves the histogram identity](../../../../TetraStereo/Combinatorics/UniversalModeTriangles.lean) on every finite abelian group. Conversely summing the three sides of the triangle histogram as a multiset recovers the pair histogram with multiplicity 214. In this family the exact pair histogram and the lag counts induce the same 118 classes, by enumeration.

A particularly small witness uses words **83** and **139**. Only six pairs in each pose occur at one isolated length near 7.263222900730 Å. Those edges form two simple paths of three edges in the first pose and one in the second, counting paths up to reversal. At a threshold of 9.575 Å the two graphs each have 5,022 edges and 56,094 triangles. Their three-edge path counts are 10,301,574 and 10,301,556, unchanged under arbitrary errors up to 0.080 Å per distance.

## One four-site count identifies all 122 distance classes

Join two atoms whenever their distance is less than 27.67463 Å. Count simple paths through four distinct vertices, identifying a path and its reverse. Extra edges are allowed. For neighborhoods $N_i$ and degrees $d_i$, the count is
\[
 P=\sum_{\{i,j\}\in E}
       \big[(d_i-1)(d_j-1)-|N_i\cap N_j|\big].
\]
Choose one neighbor on either end of the middle edge and remove repeated endpoints. Only four sites enter any summand of the expanded count. The [exact sweep](../../../../tools/ring_path_count_audit.py) gives 122 different integers. A second version uses 28.310159 Å on the two outside edges and 13.9434 Å on the middle edge. Sum over the shorter middle edges and use the wider neighborhoods in the formula.

| Words with identical pair and triangle histograms | Chirality, in order | Single threshold | Two thresholds, one count |
|---|---|---:|---:|
| 83 and 139 | Both chiral | 770396716 / 770396712 | 303305238 / 303305236 |
| 107 and 151 | Achiral / chiral | 770848978 / 770848982 | 303192004 / 303192006 |
| 179 and 295 | Both chiral | 770848218 / 770848214 | 303176820 / 303176822 |
| 283 and 313 | Both achiral | 771752900 / 771752912 | 302952644 / 302952660 |

The single-threshold counts tolerate 0.00942 Å of error per distance and the mixed counts tolerate 0.016046 Å. Each cutoff sits in a verified gap between attainable lengths. This protects the comparisons. An error of one in the final integer can already change the single-threshold result.

**Sharpness for one common threshold.** Order all 1,013 distinct exact distances as $d_0<\cdots<d_{1012}$. The only counts separating every pair of shapes use exactly the first 873, 874 or 875 levels. The supremum of guaranteed independent additive errors for *any* decoder of that one count is
\[
 e_*=(d_{874}-d_{873})/2=0.009429898885\ldots\ \text{Å}.
\]
The midpoint works for every smaller bound. To see why equality fails, a strict threshold can exclude selected lower-level edges at equality. At level 873, including all earlier edges and just two selected edges of this level gives count 770193029 for both 15 and 23. At level 874 such a selection gives 771055170 for both 3 and 5. The replay supplies the edge indices. Within the central gap any threshold lies within $e_*$ of the lower endpoint or strictly within $e_*$ of the upper endpoint. In the adjacent gaps the same alternatives apply because both gaps are shorter. If the outer endpoint is the vulnerable one, dropping the entire lower level or admitting the entire upper level produces the known collisions at 872 or 876 included levels. These adversarial tables need not be Euclidean. This optimality concerns the specified single-threshold count alone.

## Removing every atom label

[The distance decoder](../../../../tools/ring_unlabelled_audit.py) assumes a common but completely unknown atom permutation. Its metric is the minimum, over permutations, of the largest pairwise length discrepancy. Define $w$ as the difference between the two possible maximal lengths connecting the CH₂ triples at sites 5 and 11. Its exact value is between 0.774821004306 and 0.774821004307 Å.

**Every two distinct distance classes are exactly $w$ apart.** The [reflection calculation](universal-gauge-ideal.md) supplies the upper bound by matching the carbons in order and exchanging hydrogens within cells. For the lower bound we decode from any common distance table with entrywise error strictly less than $w/2$.

1. Connect atoms below 1.50 Å and delete every edge whose endpoints both have degree at least three in that preliminary graph. All C–H edges survive. A hydrogen can meet only its parent and sibling. Every intergroup edge that entered the graph joins two carbons, each also joined to its two hydrogens. The components are precisely the 72 triples.
2. Between two triples sort the nine distances. For adjacent triples the minimum, median and maximum are 1.54, below 2.164 and below 3.060 Å respectively. Each nonadjacent pair has minimum above 2.34, median above 3.14 or maximum above 3.88 Å. Testing all three against 1.94, 2.60 and 3.47 Å recovers the undirected cycle.
3. Along that cycle take the maximum of the nine distances from triple $i$ to triple $i+6$. Roles $i\bmod6$ equal to 0 or 4 give at least 8.497 Å. Roles 1 and 3 give about 6.943 Å and role 2 gives about 7.902 Å. Role 5 gives 7.541891565889… or 8.316712570195… Å according to the XOR of consecutive lift bits. An odd shift of roles pairs a low with a high. Shifts by two or four pair each transition with a low, so both words would have to be constant. A matched phase determines the transitions and therefore the word up to complement. Reversing the traversal also allows reversal of the word.

The resulting 122 orbits identify exactly the unlabelled shapes up to rigid motions including reflections. A pair at smaller distance than $w$ would have a common midpoint report inside the decoding radius. Conversely the midpoint of optimally matched tables shows ambiguity at $w/2$. For integer observations in units of $10^{-12}$ Å, the largest guaranteed inclusive bound is 387410502153 ticks. Rounding that midpoint to the nearest tick shows that one additional tick fails.

## A signed measurement completes the orientation

When translations and proper rotations alone are allowed, the word operations are rotations and **complemented** reversals. The reference cycle reversal acts by $i\mapsto10-i$ on carbon sites and reverses spatial orientation. Flipping all signs reflects through the reference plane. Together these preserve orientation. The following direct decoding argument also rules out any extra identifications.

Use the recovered cycle of triples. The smallest lag-six maximum occurs in an odd role. On that parity, only role 5 can exceed 7.8 Å, and every transition exceeds it. If no such reading occurs the word is constant. Otherwise the marked residue gives every lift. Let $X_i$ denote the barycenter of triple $i$. For a lift $i$ set $A=X_{i+3}$, $B=X_{i+27}$, $C=X_{i+51}$. The sign of
\[
 \det(B-A,C-A,X_i-A)
\]
is negative for bit zero, positive for bit one, and reversed on traversing the cycle backwards. [The coordinate replay](../../../../tools/ring_pose_audit.py) checks both directions and both settings of every lift. The anchors are planar and independent of all lift bits. The determinant magnitude exceeds 600 Å³, and its three column lengths are below 26, 26 and 4 Å. For per-atom displacement below $w/4$, each column changes by less than 0.39 Å. Multilinearity bounds the change by
\[
 0.39(26^2+2\cdot26\cdot4)+0.39^2(26+26+4)+0.39^3 < 354\ \text{Å}^3 .
\]
This recovers the proper class at up to 0.193705251076 Å displacement per atom with integer input and distance rounding. The real-coordinate argument also implies a worst-site registration mismatch of at least $w/2$ between any two distinct proper classes, by the midpoint argument after alignment. No optimal coordinate radius is asserted.

Burnside counting checks the census. The sums of fixed words over rotations, complemented reflections, ordinary reflections and complemented rotations are 4224, 384, 1152 and 96. Dividing the first two combined by 24 gives **192 proper classes**. Dividing all four combined by 48 gives 122 distance classes. Consequently 52 are achiral and 70 split into mirror pairs.

## Four atoms also suffice for the signed measurement

There is a second route that uses no identified groups or anchors. For coordinates $x_i$ put
\[
 A_{ij}=\|x_i-x_j\|^4,\qquad
 g_i=\sum_k A_{ik}(x_k-x_i),\qquad
 S=\sum_{i<j} A_{ij}\det(x_i-x_j,g_i,g_j).
\]
Exchanging $i,j$ changes two signs. Expanding the two sums inside the determinant gives a sum over paths $k,i,j,l$, each term depending on four sites. Repeated vertices contribute zero. The result is invariant under permutations, translations and proper rotations. Reflection negates it. [Lean checks the expansion and transformation laws](../../../../TetraStereo/Combinatorics/UniversalModeHand.lean) for the sum over ordered middle edges, which equals $2S$.

For this finite family $S$ vanishes **exactly** on the 52 achiral classes. Consequently the path count and the sign of $S$ determine all 192 proper classes. This sufficiency result for fixed ideal poses uses exact arithmetic. The coordinate error allowance above belongs to the barycenter decoder.

The [signed replay](../../../../tools/ring_handed_audit.py) needs only seven full evaluations. Reorder the atoms by the local hydrogen exchanges. Each path term now depends on at most four binary cell choices and therefore has multilinear degree at most four in the corresponding signs. Global reflection changes the sign of the sum, removing all even degrees. Changing back to ordinary zero-one bits gives degree at most three. Every word of weight zero, one or two has a reflection, so the constant, linear and quadratic coefficients vanish. Thus for any support $W$,
\[
 S(W)=\sum_{\substack{T\subseteq W\\ |T|=3}}S(T).
\]
There are seven chiral triple representatives up to rotation, reversal and complement, with masks 11, 19, 35, 37, 67, 69 and 137. The program evaluates each using the exact real tower. It transports the coefficients with their signs, sums over each support and checks each class. Direct full evaluations at 107 and 151 give zero and a strictly negative value respectively. The latter is a convention for these coordinates and determinant order. It conveys no CIP priority.

[Pooled atomic representations can fail to distinguish environments](https://arxiv.org/abs/2001.11696), as shown by Pozdnyakov and colleagues. [Harris, Kamien and Lubensky](https://arxiv.org/abs/cond-mat/9901174) discuss pseudoscalar chirality measures and the need for at least four atoms. [Chiral zeros](https://www.tandfonline.com/doi/abs/10.1080/00268970500217196) are a reason to check the converse explicitly. The present calculation gives a whole-ring family, an achiral/chiral collision within it and a verified finite separation. It makes no historical priority claim.

## The general reason paired readings can recover a missing pattern

Let a finite group $G$ act on sites with binary labels. For a chosen support of $k$ distinct sites count each binary pattern over the group and both global complements. Include stabilizers with multiplicity. If two labelings first differ on this support, every one-site deletion has equal histograms. Their signed bin difference $\Delta$ satisfies
\[
 \Delta(x)=c(-1)^{|x|}.
\]
Indeed, flipping any one bit negates the difference because those two bins sum to a deletion bin. Global complementation preserves the difference, so $k$ is even. Each histogram has mass $2|G|$. Hence $2^k|c|\le4|G|$. Every inequivalent pair differs on some support because on the full support the orbit itself is visible.

It follows that **all-equal counts on even supports satisfying $2^k\le4|G|$ suffice** to recover a binary labeling modulo the action and global complement. [Finite action proof](../../../../TetraStereo/Combinatorics/UniversalModeAction.lean) · [Translation case](../../../../TetraStereo/Combinatorics/UniversalModeTrianglesSmall.lean) · [Dihedral twelve-cycle](../../../../TetraStereo/Combinatorics/UniversalModeActionDihedral.lean). This bounds the number of sites in any one observation. Many supports may have to be tested. For twelve translations the bound is four. For the dihedral group of order 24 it gives six. Our separate all-atom enumeration establishes four in this particular geometry. Classical [reconstruction from translated subsets](https://people.maths.ox.ac.uk/scott/Papers/plane.pdf#page=2) uses related observations with different symmetry conventions.

**Connection to the tensor preprint.** Subtract the common mass in each bin. After dividing by $|c|$, the two residual tensors are the indicators of the even parity code and its odd coset. On any nontrivial cut $A|B$ both flattenings have rank
\[
 \frac{2^{|A|}2^{|B|}}{2^{k-1}}=2.
\]
This is the code state count in [OpenAI’s Gaussian cut formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L7023-L7039) and its [rank calculation](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L7367-L7383), with the earlier quotient description of [Forney and Trott](https://arxiv.org/abs/cs/0408038). Yet the signed difference $c(1,-1)^{\otimes k}$ has rank one over the reals and every proper marginal is zero. Low cut rank can coexist with a need to observe every site simultaneously. This argument applies to the residuals. The full histograms need not be group codes.

Suppose one observes XORs on the edges of a graph on those $k$ sites **at the same unknown registration**. Each compatible pattern can change by complementing any subset of connected components. If one component is odd the signs cancel in every observed bin. If all are even the contributions within each bin have the same sign. [Lean checks this dichotomy in terms of the invisible bit masks](../../../../TetraStereo/Combinatorics/UniversalModeActionReadout.lean). Thus any perfect matching of $k/2$ simultaneous pair readings works, and fewer leave an isolated site. For 83 and 139, compare the two offset pairs $(0,1)$ and $(2,3)$ at the same origin. The joint XOR counts in order $00,01,10,11$ are $(4,2,2,4)$ and $(2,4,4,2)$. Their separate marginals agree. The common origin supplies the information that independent pooling destroys.

## Reproduction and evidence

Run the following in the repository or the extracted archive.

~~~sh
python3 -B tools/ring_triangle_audit.py --enumerate
python3 -B tools/ring_path_count_audit.py --sweep
python3 -B tools/ring_unlabelled_audit.py
python3 -B tools/ring_handed_audit.py
python3 -B tools/ring_pose_audit.py
~~~

The [package](replay.md) contains all four direct histogram comparisons, the plateaus and sharpness witnesses, exact coefficients, lookup tables, tests and focused Lean build records. The two title examples have 90,075 distinct triangle shapes with matching multiplicities. The other three pairs each have 90,145 distinct shapes per member. The finite chemical enumeration and noise constants are independently replayable arithmetic calculations. The general identities and implications identified above are kernel-checked.
