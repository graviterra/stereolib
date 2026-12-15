# What the complete E/Z table remembers

[Geometry studies](../) · [Download the ZIP](../../packages/universal-binary.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean)

**Signed jumps on arbitrary finite graphs** · TetraStereo · 15 December 2026

[Lean counting theorem](../../../../TetraStereo/Combinatorics/UniversalSupportCounts.lean) · [Inverse solver](../../../../tools/ring_support_inverse.py) · [Count recovery](../../../../tools/ring_support_counts.py) · [The converse failure under deletion](depth-twist.md) · [Reproduction package](replay.md)

In our synthetic eight-site example, change just the last jump from 131 to 130. Every one of the 63 signed states on the intact graph survives and no new one appears. Every one of the 256 E/Z counts stays fixed. Yet two of the three pairs of paths cease to close for the all-E word.

The information lost by reporting only complete molecules is different from the information lost by reporting only feasibility. In the signed-jump model **the complete yes/no table determines every multiplicity**. Even the set of signed states can fail to tell us what happens after removing a path. In the other direction, [every proper edge deletion can agree in all counts while intact systems disagree](depth-twist.md).

## 1. What is measured

Orient the edges of a finite graph, allowing parallel edges and loops. A positive number $w_e$ belongs to each edge. A visible word is a subset $A$ of the edges, with E on $A$ and Z off it. The signed step is $w_e x_e$ where $x_e=\pm1$ on $A$ and $x_e=0$ elsewhere. Count signings admitting one common scalar height function with these directed differences. Fix one height per component. In the matched-shoulder convention Z has two hidden choices, giving the lift count $2^{m-|A|}N(A)$ for $m$ edges and $N(A)$ signings.

For a fundamental cycle matrix $C$, the criterion is $C\operatorname{diag}(w)x=0$. Integrate the steps along a spanning forest. The remaining edges agree with those heights precisely when their cycle sums vanish. A loop is its own cycle. Thus arbitrary intersections of rings are covered in this **scalar** model. Deleting an edge removes its constraint. Z keeps the equality of its endpoint heights. These are different operations.

## 2. From one bit per word to all multiplicities

The following works for any additive subgroup $M$ of integer vectors such that $2x\in M$ implies $x\in M$. In particular it works for the integer solutions of any fixed homogeneous real linear system. Write $S_A=M\cap\{0,\pm1\}^m$ restricted to vectors with support exactly $A$, and $N(A)=|S_A|$.

**Pair identity.** For any two signings $x,y\in S_A$, put $u=(x+y)/2$ and $v=(x-y)/2$. Their entries are integral and the two vectors belong to $M$. Their supports are the agreement set $B$ inside $A$ and the complementary disagreement set. Conversely any such pair $u,v$ gives the unique ordered pair $(u+v,u-v)$. Thus
\[
 S_A\times S_A\ \simeq\
 \coprod_{B\subseteq A} S_B\times S_{A\setminus B},
 \qquad
 \boxed{N(A)^2=\sum_{B\subseteq A}N(B)N(A\setminus B).}
\]
Each summand counts the pairs with that exact agreement set, so the entire distribution of disagreements between two signings of the same word is recoverable.

**Inverse.** $N(\varnothing)=1$. For nonempty $A$, remove the two extreme terms and call the remaining sum $P(A)$. An infeasible support has count zero. On a feasible support,
\[
 \boxed{N(A)=1+\sqrt{1+P(A)}.}
\]
Indeed $(N(A)-1)^2=1+P(A)$ and $N(A)>0$. Determine the values in increasing order of support size. The [Lean file](../../../../TetraStereo/Combinatorics/UniversalSupportCounts.lean) proves bijectivity, the convolution, the square test and uniqueness from zero patterns with the halving hypothesis. Without that hypothesis the integer equation $x+y=0$ and the congruence $x+y=0\bmod 2$ have the same supports but counts two and four on the pair.

**Which bits supply information?** A positive $P(A)$ already forces feasibility. Call a nonempty feasible support primitive when it has no partition into two nonempty feasible supports. Exactly these supports have count two. Every feasible support partitions into primitives. Conversely unions of disjoint primitives are feasible by addition. Primitives need not be inclusion-minimal. With weights $(1,1,2)$ in a single equation, the full triple is primitive even though the first pair is feasible.

This statement also holds for the individual signings. On a decomposable support there are at least four signings. Given $x$, choose $y\ne\pm x$ and split the pair as above. Both parts are nonempty restrictions of $x$. Iterate. Every signed state is a disjoint sum of oriented primitive signings.

### What the square test detects

Suppose the only nonempty supports are $12,34,13,24,1234$. The four pairs have two signings each, so $P(1234)=16$. The required square would be 17. This table is impossible, despite being closed under disjoint union.

The test alone is insufficient. The family $\varnothing,12,13$ passes. Orient the two pairs to agree on 1 and subtract. This forces the missing pair 23. Also, incomplete observations are insufficient. With two blocks of two sites restricted to EE or ZZ in each block, weights $(1,1,1,1)$ and $(1,1,2,2)$ permit all four queries but give six and four signings on all E.

### Fast recovery and a query lower bound

The [implementation](../../../../tools/ring_support_counts.py) uses the ranked subset convolution of [Björklund, Husfeldt, Kaski and Koivisto](https://arxiv.org/abs/cs/0611101). Store $C_i(T)=\sum_{B\subseteq T,\ |B|=i}N(B)$ for ranks $1\le i<k$. Möbius-invert $\sum_{i=1}^{k-1}C_i(T)C_{k-i}(T)$ in $T$. This selects pairs with union exactly $T$. At $|T|=k$ the two sets must be disjoint. Recover the new counts by integer square root and transform just the new layer. The cost is $O(m^2 2^m)$ arithmetic operations including exact root calls and $O(m2^m)$ integer storage for $m\ge1$. For a valid table entries in each transformed layer are at most $3^m$ and intermediate magnitudes in the inversion are at most $m18^m$. This is exponential in sites, nearly linear up to logarithmic factors in explicit table size.

For an unknown homogeneous system, a deterministic oracle algorithm recovering every count needs all $2^m-1$ nonempty queries in the worst case. On the all-negative transcript any unqueried nonempty support could be the sole nonempty support, realized by the line through its indicator. This lower bound concerns yes/no queries about arbitrary homogeneous systems.

## 3. Which signs are still hidden?

Take one representative per primitive support. Its only alternative is its negative. Form the bipartite incidence graph of sites and primitive supports, labeling each incidence with the sign of that coordinate in the representative. Reversing a representative or a coordinate switches all labels at one vertex.

**Exact residual information.** Two systems with the same support table have identical signed states up to a fixed coordinate reorientation if and only if the incidence sign products around every cycle agree. Necessity follows by cancellation of vertex flips. For sufficiency, choose a spanning forest and flip vertices to make all its edges positive. Each remaining edge is now determined by its fundamental cycle product. The signed primitives agree, hence so do all their disjoint sums. This uses the classical [switching criterion for signed graphs, Zaslavsky, pp. 51–52](https://davinci.fmph.uniba.sk/~matok1/diplomovka/sources/Zaslavsky-former.pdf#page=6). The incidence graph here is constructed from the observed language. Its cycles need not be cycles of the molecule.

For example take the scalar equations with coefficients $(85,43,1,4,16,64)$ or $(85,75,1,4,16,64)$. Both have exactly two nonempty supports, each omitting one of the first two sites. On the last four sites the primitive representatives have minimum disagreement one in the first system and two in the second. To verify, expand 85 as $1+4+16+64$, 43 as $-1-4-16+64$ and 75 as $-1-4+16+64$. The combined digit coefficients lie between $-3$ and $3$. Reduction modulo four forces each to vanish. Activating both leading sites would require a digit of magnitude two in the tail. Thus within-word disagreement statistics do not recover the relative orientations of different words.

### Recovering independent factors without orienting a single sign

For a feasible support $A$, put a hyperedge on each primitive $D\subseteq A$ with feasible complement in $A$. The connected components give the finest Cartesian factorization of $S_A$ across coordinates. To see this, a cut crossed by no hyperedge splits every signing into valid pieces by the primitive decomposition. Any such pieces recombine. Conversely orient a crossing primitive and its complement. Reverse the primitive alone. If the signed set factors across the cut, reverse one side by recombining a signing and its global negative. Halving the sum and difference then shows both restrictions are valid. For the two signings differing on the primitive, the half-difference of their restrictions gives a signing on each side of the primitive. This contradicts primitivity. This consequence concerns signed solutions of a fixed word.

## 4. The inverse problem on a specified graph

**Theorem.** For any finite graph and complete Boolean table, positive real magnitudes realizing exactly the table exist if and only if positive integer magnitudes do. The following finite procedure finds them or rejects. It makes no genericity assumption about the input graph or weights.

1. Apply the square and disjoint-union checks. Require the empty word. Mark all count-two supports as primitives. Every requested support is a disjoint union of these by induction using $P$.
2. Choose one signing $s$ of each primitive. Switch a spanning forest of the primitive incidence graph positive and enumerate only chord signs. Allow the unknown weights $u$ to have either sign, excluding zero. A column switch is absorbed by changing the sign of $u_e$. The resulting search covers every possible realization.
3. Intersect the equations $C\operatorname{diag}(s)u=0$ for the chosen primitives. Let $V$ be their rational nullspace, also viewed over the reals. Test that no coordinate vanishes identically on $V$. For each signing $z$ of each forbidden support test that at least one row of $C\operatorname{diag}(z)$ is nonzero as a linear form on $V$. One representative per reversal suffices. A failed test rules out this branch.
4. Choose one nonvanishing row per forbidden signing and include the coordinate forms. In an integer basis of $V$ over the rationals, assign coefficients in order. When the last variable with nonzero coefficient in a form is reached, that form forbids at most one integer. Among $0,\ldots,F$ some choice remains for $F$ forms. This produces one integer vector avoiding all forbidden equations simultaneously. Return its coordinatewise absolute values. Reorienting the corresponding signing coordinates is a bijection on every word.

Every positive answer works for all requested supports by disjoint addition and excludes every forbidden signing by construction. Conversely a real witness, switched as in step 2, would survive these tests. In particular the real and rational nullspaces of the integer equations have the same basis after extending scalars.

**Search and bit bounds.** The [solver](../../../../tools/ring_support_inverse.py) intersects one signed primitive at a time. If any allowed signing vanishes under every cycle equation on the current space, that support is already covered throughout the branch. Otherwise each child strictly decreases dimension. There are at most $m$ branching stages on a path, at most $2^m$ children per stage, at most $2^m$ support visits per path and at most $3^m$ ternary tests per leaf. Normalized integer elimination retains one free coordinate per remaining basis vector. After $r$ pivots each vector is supported on the pivot columns and its own free column. The pivot minor is nonsingular by elimination. The primitive integer vector there is bounded by the $r$-row cofactors, at most $r^{r/2}$ by Hadamard's inequality, with bound one at rank zero. Intermediate cross-products before normalization also have polynomial bit size.

For $m\ge1$ there are at most $F=m+(3^m-1)/2$ forms. A successful witness has maximum magnitude at most $mF m^{m/2}$. After processing vertex indices, the resulting worst-case time is $2^{O(m^2)}$ bit operations, quasipolynomial in the complete table length. The bound is a written analysis of the exact algorithm. No comparable bound on continuous three-dimensional reconstruction is inferred.

The witness size can itself be substantial. On a single cycle with only the all-Z word feasible, all subset sums of the weights are distinct. In increasing order, the first $j$ weights have $2^j$ distinct integer subset sums in the interval from zero to $j w_j$. Hence $j w_j \ge 2^j-1$, forcing a total of $\Omega(m^2)$ bits even on one ring.

### When the graph is unspecified

A complete table comes from some homogeneous real linear system exactly when a choice of signed primitives spans no ternary vector on a forbidden support, assuming the preliminary checks. Necessity follows by containment. For sufficiency take the span itself as kernel. In fact one integer equation suffices. Choose a row annihilating the span and avoiding each forbidden vector by the same finite avoidance argument. If singletons are forbidden all its entries are nonzero and their signs can be absorbed. A single scalar ring then reproduces the whole support language. This says nothing about reconstructing the original topology.

A feasible singleton means that its column is zero in every realizing linear system. Remove these sites, build one cycle on the remaining sites and add back the free sites as bridges. One active column uses a loop, two use parallel edges and zero need no cycle. The algorithm checks the entire table including the bridges, so a missing combination with a free site still causes rejection. The [equation routine](../../../../tools/ring_support_inverse.py) returns zero coefficients for the bridges. In particular, an arbitrary homogeneous system on this finite alphabet can be replaced by one nonnegative integer row up to a fixed coordinate reorientation.

### A complete census on four labeled sites

Among the 65,536 Boolean tables, exactly **157** arise from homogeneous real linear systems and **104** admit a strictly positive scalar equation. All 157 already occur among the 6,561 integer coefficient vectors with entries zero through eight. This bounded search supplies witnesses. The inverse decision and the independent span enumeration supply the upper bound.

Every allowed ternary set is the intersection of the ternary cube with its own real span. There are 40 nonzero ternary directions up to reversal. Enumerate the spans generated by subsets of these directions by adding one independent direction at a time. Reduction modulo 101 preserves all independence and containment tests since the absolute value of every relevant nonzero minor is at most 16. Thus the enumeration is exact over the reals. The [independent census](../../../../validation/check_ring_support_spaces.py) obtains 1, 40, 362, 680 and 1 distinct spans in dimensions zero through four. Their 1,084 signed sets give 189 classes up to independent coordinate reversals, with site labels held fixed. For 141 support tables there is just one class. Six tables admit two, four admit three and six admit four.

## 5. Eight-site replay and scope

For the [synthetic input](../../../../validation/fixtures/ring-support-c68.json) the solver is given only the seven-vertex graph and 256 bits. It returns $(1,1,3,3,1,1,1,4)$. Direct forward evaluation gives 240 infeasible words, three with 32 lifts, seven with 64, five with 128 and one with 256. The total is 1,440. The recovered jumps are in arbitrary units. All counts agree with the original. The [companion note](depth-twist.md) shows explicitly how different the deleted networks can be.

The [count replay](../../../../validation/check_ring_support_counts.py) compares against direct enumeration of 72 systems and 78,728 support and disagreement choices. The [graph replay](../../../../validation/check_ring_support_inverse.py) tests 29 small multigraphs and exhausts the 256 tables each on a triangle and three parallel edges. Exactly nine and two respectively are realizable. Run from the project root with Python 3.11 or newer.

~~~sh
python3 -B validation/check_ring_support_counts.py
python3 -B validation/check_ring_support_inverse.py
python3 -B validation/check_ring_support_spaces.py
echo '{"feasible":[true,false,false,true,false,false,false,true]}' | python3 -B tools/ring_support_inverse.py
echo '[true,false,false,true,false,false,false,true]' | python3 -B tools/ring_support_counts.py
echo '{"n":3,"edges":[[0,1],[1,2],[2,0]],"feasible":[true,false,false,true,false,false,false,true]}' | python3 -B tools/ring_support_inverse.py
~~~

This is a recognition theorem for exact signed scalar jumps on arbitrary finite graphs. The inverse proof, graph reduction, complexity analysis and factorization arguments are written results. Lean checks the abstract counting theorem. Python verifies finite replays. Additional angle, contact, CIP, thermodynamic or measurement constraints can break the linear model. The [three-dimensional placement algorithm](README.md) addresses a different question. No claim of historical priority is made.
