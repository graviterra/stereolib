# When the error forgets the ring, count the assignments

[Geometry studies](../) · [Download the ZIP](../../packages/universal-gauge.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalGaugeResults.lean)

Research note · TetraStereo · 15 December 2026

[Interactive decoder](universal-gauge.html) · [Geometric derivation](ideal.md) · [Lean results](../../../../TetraStereo/Combinatorics/UniversalGaugeResults.lean) · [Reproduction package](replay.md)

Imagine comparing an unknown ring with a library of reference structures. Carbon labels are fixed. Each pair of hydrogens attached to a carbon may exchange names, with the same choice used throughout that comparison. How much can we learn from the best agreement?

In an ideal model of C₇₂H₁₄₄, twelve carbon atoms can lie above or below the plane of the others. Identifying sign words related by reflection in this plane gives 2,048 classes. At any one bond radius of at least three, the minimum worst error is the same for **every distinct pair of classes**. At radius eight, minimizing the error in squared distances gives **97 different numbers of optimal assignments** among distinct classes. Four comparisons to known structures suffice in the worst case to recover the entire sign pattern up to reflection, using only these counts. Three cannot always work.

The unknown is a labelled geometric configuration from this family. The count is a mathematical query on two configurations. Experimental access to it is an open question. The distinction is particularly important here because rounding coordinates can remove almost all the exact ties.

## 1. What survives the minimum?

Number carbons from 0 to 71 in ring order. Bit $j$ of a word $w$ changes the sign of the height at carbon $6j+5$. Each carbon carries two ideal tetrahedral hydrogens. A mask $x$ exchanges the two H labels at sites with $x_i=1$. For pairs of atom labels $a,b$ no more than $r$ bonds apart, minimize

$$
D_r(w,v)=\min_x\ \max_{a,b}
\left|\,d_w(a,b)^2-d_v(xa,xb)^2\,\right|.
$$

Write $N(w,v)$ for the number of masks attaining this minimum at $r=8$. The [geometric derivation](ideal.md) gives exact coordinates, a local lower bound and a matching whole-ring upper bound. Its [integer and radical replay](../../../../tools/ring_ideal_exchange_audit.py) tests all 16 ordered pairs of neighboring lift patterns and all 2,048 masks on each eleven-carbon patch. For distinct classes $D_8$ is approximately 12.287579583622 Å². Here are three comparisons with precisely that optimum.

| First word | Second word | Relative change | Optimal assignments |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 512,000,000,000 |
| 1365 | 1364 | 1 | 385,271,988,224 |
| 0 | 1365 | 1365 | 68,719,476,736 |

The first two rows have the same relative change. The surrounding sign pattern survives in the number of minimizers. Ordinary length errors give a useful control. At every radius of at least three, each distinct pair of classes has exactly 4,096 minimizing masks for ordinary lengths. These are also precisely the masks that attain all the ordinary and squared optima simultaneously. At radius eight the extra squared-distance minimizers carry the information.

### From one number to a partition

Put $d=w\oplus v$. A **cut** is an edge of the twelve-position circle on which $d$ changes. For nonconstant $d$ there are at least two. Delete all vertices touching cuts. Among the remaining $f$ vertices, keep edges across which $w$ changes. Retain isolated vertices. The components are paths. Let their sizes in vertices be $\lambda_1,\ldots,\lambda_s$.

The [transfer formula](ideal.md) requires the two states at a cut to be zero. Each allowed matrix entry elsewhere is $8\cdot 2^{-z_j-z_{j+1}}$ with $z_j$ a binary state. On a retained edge the pair $(1,1)$ is forbidden. Thus each selected vertex contributes $1/4$ and the allowed selections are independent sets on these paths. For a path of order $t$ multiply the weighted independent-set sum by $4^t$ to get $q_t$. Splitting on its last vertex gives

$$
q_0=1,\quad q_1=5,\quad q_t=4(q_{t-1}+q_{t-2}),\qquad
N=2^{36-2f}\prod_i q_{\lambda_i}.
$$

A single count recovers **all component sizes with multiplicity**, without locating them around the ring. Let $P_0=0,\ P_1=1,\ P_{t+2}=2P_{t+1}+P_t$. Substitution in the recurrence gives $q_t=2^{t-1}P_{t+2}$ for $t\ge1$. Each $P_{t+2}$ has a prime divisor absent from all earlier positive-index Pell numbers. This classical fact is stated by [Faye and Luca, p. 232](https://emis.de/ft/22866#page=2). Since 2 already divides $P_2$, that prime is odd. At the largest size occurring in either of two candidate partitions, only that size can contribute this prime. Its exponent determines the number of such parts. Cancel their factors and descend.

For the twelve-cell case the [kernel check](../../../../TetraStereo/Combinatorics/UniversalGaugeHistogram.lean) uses explicit prime witnesses $5,3,29,7,13,17,197,41,5741$ for sizes one through nine, avoiding dependence on the general number-theoretic result. Two cuts touch at least three vertices, so nine is sufficient.

For a cycle of $k\ge3$ cells **assuming these same three transfer matrices**, replace 36 by $3k$. Every partition of every $f$ from zero through $k-3$ occurs. Make one constant run of $d$ of length $f+2$. Fill the remaining positive number of positions with an odd number of alternating runs of length one or two. Use all singletons when the remainder is odd and merge two when it is even. On the free path prescribe the changes of $w$ inside each desired component and no changes across the component boundaries. Complete $w$ outside the path. This gives exactly $\sum_{f=0}^{k-3}p(f)$ possible off-diagonal counts, where $p$ is the partition function.

The count also determines $k$ itself. The empty selection gives $N\ge 8^k$, bounding the search for the largest part. Divide out the odd parts of the Pell factors in descending order. Each remaining power of two is accounted for by
$$
3k=\nu_2(N)+f+s-\sum_i\nu_2(P_{\lambda_i+2}).
$$
The [decoder and frequency calculation](../../../../tools/ring_exchange_spectrum.py) recover all 97 partitions at $k=12$ and count their frequencies over 2,096,128 unordered pairs of distinct classes. Only 48 pairs attain the largest multiplicity. This extension in $k$ is an arithmetic theorem about a transfer law. Its geometric verification here is for $k=12$.

## 2. How many counts identify the word?

All queries return the exact integer $N$ with no noise. The two experiments have different information requirements. An absolute reference specifies a known second word. A relative probe requires comparing the unknown with a prescribed modification of itself. The distinction affects the sharp answer.

| Query on unknown $w$ | All choices fixed in advance | Choices may depend on previous answers |
|---|---:|---:|
| $N(w,v)$ for a known $v$ | 5 | 4 |
| $N(w,w\oplus d)$ for a chosen $d$ | 7 | 6 |

These minima are finite computational results. The [interactive page](universal-gauge.html) implements both absolute strategies and the fixed relative strategy. Try word 28. The first three known references reduce 2,048 possibilities to 226, then 29, then 9. Reference 27 separates the last nine. In contrast, each minimum-error comparison to a known reference only tests whether the two classes coincide. Worst-case recovery from that response alone takes 2,047 tests. For a prescribed relative flip the minimum error is independent of the unknown word.

### Known references

Five fixed words $458,238,2006,483,1976$ yield 2,048 distinct response vectors. Even merging the response for an exact match into the smallest off-diagonal response leaves the vectors distinct. To exclude four, form the full class-by-reference table. For each pair of candidate words tied on the first reference store the bitset of all references on which those two words tie. For each next two references, every bitset containing both excludes all of its members as fourth references. No fourth reference survives. Simultaneous rotations and reversal permute the response table. The search orders each orbit contiguously and moves a member of the earliest orbit of a proposed panel to its first position. This covers all 730,862,190,080 four-subsets by 31,507,417,820 trials including symmetry duplicates. A smaller separating set could be padded to four.

For the adaptive upper bound, start with $1107,525,1400$. The 1,481 resulting groups have at most nine candidates each. Where necessary, the least reference in $0,\ldots,27$ separating the remaining group completes the test. For the lower bound the [exhaustive program](../../../../tools/ring_exchange_reference_bound.py) fixes the first reply at 85,899,345,920 and chooses the modal reply to the second probe among the 324 survivors. It checks all choices of a third reference against the remaining candidates.

There is also a shorter [partition-based obstruction](../../../../tools/ring_exchange_spectrum.py). Express the unknown and later reference words relative to the first reference by XOR. Retain unknowns giving one free vertex. For the second response keep the larger of the sets giving one free vertex or two isolated free vertices. Each set forces a single answer. At least 26 candidates survive. For every third reference the program finds more candidates sharing a value of $f$ than the $p(f)$ available replies, or two candidates with the same number of isolated free vertices and no other free vertices. This covers all $2,048^2$ second and third differences using the standard library.

### Relative probes

The [Lean decoder](../../../../TetraStereo/Combinatorics/UniversalGaugeProbe.lean) gives an elementary construction conditional on the transfer law. Leave just edges $i-1,i,i+1,i+3$ uncut. The eight other edges contribute a multiple of a rank-one projector. In the three-edge run only its middle transition can influence the answer. The product gives $8^9\cdot800$ on equal signs and $8^9\cdot768$ on different signs. Eleven queries recover the adjacent differences along a spanning path. Integrating from a chosen first sign determines the word modulo complementation.

The [sharper search](../../../../tools/ring_exchange_probes.py) needs just $480,1,62,264,4,2032,1921$ as fixed flips. A cut also removes any dependence on the neighboring edge transitions. Restricting to the remaining transitions, the replay verifies the response partitions of every probe. There are 258 nonconstant columns after merging duplicates. To rule out six, each pair of candidate words requires at least one chosen column separating it. The program uses a subset of 1,179 such necessary conditions for pruning. It checks every surviving design on all 2,048 classes. Twenty possible first-column orbits leave 6,014 final checks and no solution.

For adaptive probes the first three flips $2047,256,60$ leave 1,158 groups, each of size at most 21. The search finds a decision tree of depth at most three in each group. To rule out five queries, take a first probe and ask whether **every** group of identical replies can be separated in four more rounds. Recursively, a group is solvable if some next probe makes every nonempty child solvable at depth one less. A singleton is solved already. For 18 first-probe orbits it suffices to retain the 162 words with isolated transitions. For the last two orbits retain 486 words allowing at most one adjacent pair of transitions. Every first choice has an unsolvable group even on its restricted domain.

## 3. When can local relations be combined?

The incidence pattern of a ring system identifies the labels on which its parts must agree. Its feasibility also depends on what the parts require there. Consider three binary variables on a triangle. Three equality relations have two global assignments. Replacing the last equality with inequality preserves the incidence pattern and the support at every single vertex. Every two relations still have a common assignment, but the cycle has none. Both cases run through the [Lean examples](../../../../TetraStereo/Combinatorics/UniversalGaugeReplay.lean).

For finite local relations, let a row specify values at any subset of a common label set. Select one row per relation. The following criterion is exact on any overlap graph.

> A global assignment exists if and only if one simultaneous row selection has equal entries wherever two selected rows specify the same label.

Necessity is restriction. For sufficiency take the first specified value at each label. Agreement makes the choice independent of the row used. Labels absent from all selected rows remain unspecified. The [executable construction](../../../../TetraStereo/Combinatorics/UniversalGaugeJoin.lean) returns this union and proves success equivalent to existence. It needs a covering list of labels and decidable equality of values. Arbitrary finite spatial alternatives must already be expressed in a shared frame. Independently moving local coordinates require the additional motion and closure conditions in the earlier TetraStereo note.

### Two choices per site

An observation has two owners $i,j$ and four costs $w_{ij}(a,b)$ for $a,b\in\{0,1\}$. The owners can coincide. A literal $u=(i,a)$ asserts one choice and $\bar u$ asserts its opposite. A forbidden joint choice $u,v$ gives the directed implications $u\to\bar v$ and $v\to\bar u$, each carrying its cost. Keep the largest weight on a repeated arc and zero on an absent one. At tolerance $\varepsilon\ge0$ retain just weights **strictly greater** than $\varepsilon$. The implication criterion is the classical [2-SAT result of Aspvall, Plass and Tarjan](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf). The [Lean proof](../../../../TetraStereo/Combinatorics/UniversalGaugeLogic.lean) also treats arbitrary site types for the existence statement.

Let $Z_{uv}$ be the largest minimum edge weight on any nonempty directed path from $u$ to $v$, initialized at zero if there is none. Use the [max–min path product](https://toc.ilab.sztaki.hu/articles/v005a009/index.html) and adjoin the reflexive diagonal separately. A threshold is feasible exactly when no complementary literals reach each other in both directions. Hence the exact least tolerance is

$$
\varepsilon_*=\max\left(\{0\}\ \cup\
 \left\{\min(Z_{u\bar u},Z_{\bar u u})\mid u\ \text{a literal}\right\}\right).
$$

At equality the conflicting cycle is broken. The decoder compares each pair of complementary Boolean reachability rows lexicographically, preferring the smaller row. Along an implication the selected row can only shrink and its opposite can only grow.

For simultaneous prescribed literals $P$, opposite pins make the request impossible independently of tolerance. Otherwise also take the maximum over $Z_{u\bar v}$ for $u,v\in P$. Consequently **two pins suffice to witness the entire change in the threshold** for any nonempty request, allowing the same pin twice. They need not have the same full solution set as the request. Given any feasible mask and compatible pins at a fixed tolerance, [repair](../../../../TetraStereo/Combinatorics/UniversalGaugeLogicPins.lean) changes only bits every pinned solution would have to change. This proves optimality for every positive additive weight on changed bits.

The [materialized Lean solver](../../../../TetraStereo/Combinatorics/UniversalGaugeMatrix.lean) uses at most $8m+16n^3+4n^2+4n$ [comparison charges](../../../../TetraStereo/Combinatorics/UniversalGaugeMeter.lean) for $n$ sites and $m$ supplied readings. It compares [ordinary lengths exactly](../../../../TetraStereo/Combinatorics/UniversalGaugeRadical.lean) from rational squared distances. The [coordinate bridge](../../../../TetraStereo/Combinatorics/UniversalGaugeCoordinates.lean) applies the attaining mask to two rational frames. At zero error, three-hop coverage and a connected dominating carbon core with full-rank closed stars suffice to recover its entire carbon distance table.

For arbitrary finite site domains of sizes $s_i$, group successive alternatives in pairs and duplicate an unpaired final entry. The [finite solver](../../../../TetraStereo/Combinatorics/UniversalGaugeFinite.lean) takes the best of $\prod_i\lceil s_i/2\rceil$ binary subproblems. It charges at most the above comparison bound plus one per subproblem. It handles both an empty domain and an empty set of sites. For explicit rows the all-pairs version uses $m=n^2$. Generating the products can cost exponential time and memory. The meter excludes that work, scanning a row for disagreements, extracting coordinates, indexing and the bit complexity of scalar comparisons.

The [separate Python solver](../../../../tools/ring_bottleneck_audit.py) sorts exact cost levels, binary searches the tolerance and computes strongly connected components. It supplies an attaining mask. For a positive optimum it also supplies a fixed obstructing pair or two contradictory implication paths for smaller tolerances. The verifier checks these without solving again. The implementation passed 480 seeded comparisons with exhaustive enumeration. Its equivalence to the Lean implementation has not been machine-verified.

## 4. The jump from two labels to three on a single ring

An abstract pair-cost table can trivially express graph coloring. The spatial question is whether **two actual frames of a single scaffold** can express it using just the distance between one specified hydrogen at each of two sites. They can, for either metric. The following construction uses ideal labelled point geometry and arbitrarily long-range observations.

Take a graph on $n>0$ vertices with $m$ listed edges. In diamond coordinates a C–C edge has length $\sqrt3$ and C–H length is $\rho\sqrt3$ for $0<\rho<1$. The [polygon](../../../../TetraStereo/Combinatorics/UniversalGaugeTripodSpatial.lean) is a simple closed walk with $616n+4$ distinct carbon vertices. Its $4n$ methyl centers are at $(8i,8i,8i)$ with parent bonds parallel to $(1,1,1)$. All ring vertices, methyl centers and their three H tips are distinct in [both frames](../../../../TetraStereo/Combinatorics/UniversalGaugeTripodAssembly.lean). At the methyls, a half turn about the parent axis followed by cyclic relabelling supplies a 60-degree intermediate arm. The two frames have the same carbon coordinates.

Each graph vertex $i=0,\ldots,n-1$ receives four sites. Put $L=20n$.

| Stage | Center index | Reference phase of the specified H |
|---:|---:|---:|
| 0 | $i$ | 0° |
| 1 | $i+L$ | 60° |
| 2 | $i+n$ | 60° |
| 3 | $i+n+L$ | 120° |

The moving frame has aligned tripods. A cyclic relabelling chooses one of three phases 120° apart. Observe adjacent stages of each vertex and, for each listed graph edge $(i,j)$, stages 0 of $i$ and 3 of $j$. These $3n+m$ readings form a bipartite graph on even and odd stages. They are generally distant in the molecular graph.

The common axial squared contribution for center indices $s,t$ is $192(s-t)^2$. The cross term vanishes because every center lies on the same line. In units of $\rho^2$, the transverse squared contribution in the reference is $8/3,0,8/3$ on the three chain edges and 8 on a graph edge. In the moving frame it is 0 for equal colors and 8 otherwise. Thus a squared-error tolerance of $4\rho^2$ copies a single color through all four stages and requires different colors on each graph edge. For ordinary lengths the same conclusion holds at $\rho^2/(7L)$. The proof uses the fact that each compared index difference lies between $0.9L$ and $1.1L$.

In fact there are only two possible optimum values. Write $U=192L^2$ and $S(a)=\sqrt{U+a\rho^2}$. The [exact threshold theorem](../../../../TetraStereo/Combinatorics/UniversalGaugeDichotomy.lean) gives

| Metric | Three-colorable | Otherwise |
|---|---:|---:|
| Squared distance | $(8/3)\rho^2$ | $(16/3)\rho^2$ |
| Ordinary distance | $S(8/3)-S(0)$ | $S(8)-S(8/3)$ |

The two 60-degree edges always have the same axial separation $L$. Each costs one of the two values. Violating the middle or graph edge costs strictly more than either. Assigning stage colors $(0,0,0,1)$ everywhere avoids those larger penalties on any graph. This proves the upper alternative even without a proper coloring. At the lower threshold the [bijection](../../../../TetraStereo/Combinatorics/UniversalGaugeRing.lean) is between graph colorings and cyclic choices of arms. Allowing arbitrary permutations preserves feasibility, though the two unused arm names can be interchanged.

By the classical hardness of [graph three-colorability](https://www.sciencedirect.com/science/article/pii/0304397576900591), this is an NP-hard family of fixed-frame label-matching problems. For example, fixing $\rho=1/2$ keeps the coordinates and decision thresholds rational with polynomial encoding length. A proposed labelling is checkable in polynomial time by the radical comparison. This complexity interpretation uses the classical external result and the explicit construction. Lean checks the geometric equivalence. It does not formalize the complexity class. The result places no hardness claim on short-range-only data, freely deformable structures or IUPAC nomenclature. Other scaffold hydrogens, energy minima, torsional persistence and synthetic accessibility remain unverified.

## 5. What precision and symmetry change

For the ideal sign family, one can choose optimal hydrogen labellings coherently over all 4,096 frames. Coherence means the mask for $w$ to $v$ XOR the mask for $v$ to $u$ equals the mask for $w$ to $u$. The [anchored representation](../../../../TetraStereo/Combinatorics/UniversalGaugeTransportCount.lean) yields exactly $2^{24564}$ families under the established joint mask rule. Yet no such family respects the [specified midpoint reversal](../../../../TetraStereo/Combinatorics/UniversalGaugeTransportSymmetry.lean). Reversal fixes that midpoint and sends the half-positive, half-negative word to its complement. The anchored bit there would have to equal its opposite. For the abstract rule with one midpoint per block an equivariant choice under shifts and reversal exists exactly for an odd number of blocks.

For words 0 and 1, the number of masks simultaneously attaining both metrics at every radius from 2 through 38 is particularly sensitive to coordinate export.

| Coordinate construction | 9 decimal places | 10 | 11 |
|---|---:|---:|---:|
| Earlier export with intermediate carbon rounding | 1 | 2 | 0 |
| Ideal coordinates rounded once at the end | 2 | 0 | 1 |
| Exact ideal coordinates | 4,096 | 4,096 | 4,096 |

The last row is the unrounded control. Zero means each individual problem has optimizers but their intersection is empty. The [sensitivity replay](../../../../tools/ring_exchange_precision.py) pools the strict implications at the individually certified optima. It records common masks or contradictory paths. The [stability theorem](../../../../TetraStereo/Combinatorics/UniversalGaugeStability.lean) shows that if each point in each frame moves by at most $\delta$, the minimum ordinary length error changes by at most $4\delta$. A formerly optimal mask is then within $8\delta$ of optimal. Very small changes in the objective can coexist with discontinuous changes in multiplicity. The exact decoder should therefore be interpreted as an identifiability result for the model.

## Reproduction and limits

The [package](replay.md) includes the source closure of the focused Lean target, the exact arithmetic audits, the search results and the offline decoder. The [entry module](../../../../TetraStereo/Combinatorics/UniversalGaugeResults.lean) separates unconditional finite algorithms from consequences of the stated geometric hypotheses. The integer replay establishes the specific transfer matrices for the ideal 72-cycle outside Lean. The archive contains the computational lower bounds for the sharp query counts. The general Pell assertion uses the cited external theorem beyond the nine explicitly verified sizes.

This work decides finite common selection, with a complete comparison count for the stated kernel. Universal chemical realizability still requires a justified domain of physical alternatives, a connection to the runtime that generates them and independent validation of the chemical assumptions. A count of permissible name exchanges is neither a count of experimentally populated conformers nor a prescription for assigning stereodescriptors.
