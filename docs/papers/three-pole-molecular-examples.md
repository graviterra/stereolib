# How many trefoils can a straight three-pole graph contain?

A seven-carbon graph illustrates a distinction the individual atom descriptors miss. Four CH sites each join the same three other carbons. In two explicit drawings, the CH sites have the same ordered local hands, and every pair of CH sites gives the same majority comparison. The two drawings have the same spatial-graph homology with all atom numbers fixed. Yet one has a unique right-handed trefoil ring and the other a unique left-handed one. No atom exchange can remove this distinction. Three [eleven-atom coordinate files](data/three-pole) give the drawings and the literal reflection.

This example belongs to an infinite family. Write $K_{3,n}$ for the simple complete bipartite graph with three ordered base sites and $n$ other sites, called apices. In straight three-dimensional embeddings there is an exact formula for the number of knotted cycles. **Every integer between zero and the following maximum is attained**.
$$
 M(n)=
 \begin{cases}(n^3-n)/24 & n \text{ odd},\\
 (n^3-4n)/24 & n \text{ even}.
 \end{cases}
$$
For $n=3^k$, a drawing attaining this maximum can have every knotted ring of the same hand. Only the seven-carbon example is presented as a formally valence-compatible hydrocarbon graph. Nothing in these results establishes energetic feasibility.

## One cyclic triple gives exactly one knotted ring

For a general-position drawing separate the apices by the two sides of the base triangle's plane. On either side, project parallel to a fixed transverse direction onto the plane. Write $\lambda_i(X)$ for the three barycentric coordinates of the projection of apex $X$, and $h_X$ for its signed height. Order the apices on that side independently by each of the three numbers $q_i(X)=\lambda_i(X)/|h_X|$. Changing the transverse projection adds a common constant in each coordinate on each side. The majority comparison $X\to Y$ holds if at least two coordinates place $X$ before $Y$. This is a tournament, with precisely one arrow between each pair.

Fix any three apices. Together with the three base sites they form $K_{3,3}$, containing six undirected Hamiltonian hexagons. The following local statement is the finite ingredient of the theorem.

* If the apices are all on one side and the three majority arrows form a directed cycle, exactly one of the six hexagons is a trefoil.
* In every other case all six are unknotted.

Here is an exhaustive proof of the ingredient, using the independently checked [six-point realization theorem](six-vertex-ring-motion.md). For apices $X,Y$ on the same side, write $Y=aX+\sum_i b_iU_i$ in the affine frame $X,U_0,U_1,U_2$. The sign of $b_i$ is the sign of $q_i(Y)-q_i(X)$, since $a=h_Y/h_X$. Each coefficient is a ratio of ordered tetrahedron determinants, so the three majority arrows come directly from signs. Separately, on integer Cartesian representatives, apply [Calvo's polygon test](https://doi.org/10.1142/S0218216501000834) to each of the six cycles. The [exact replay](../../validation/ring-chronology/check_three_pole_trefoils.py) makes all 18,720 comparisons. Every one of the 2,160 mixed-side order types and 936 same-side transitive types has six unknots. Each of the 24 same-side cyclic types has exactly one trefoil. Every realization in an open sign region is connected to its representative through uniform placements, so the test covers all general-position drawings.

Every simple cycle in $K_{3,n}$ uses either two or three of the base sites. A four-edge polygon cannot be knotted. Each six-cycle belongs to exactly one of the tested triples. Thus the total is the sum of the numbers of directed triangles in the two side tournaments. Nongeneric embedded placements admit a sufficiently small general-position perturbation within the open embedding space. That perturbation preserves all cycle knot types. Counting knots, and the resulting upper bound, do not require imposed tetrahedral constraints.

## Upper bound, and how to realize every intermediate count

For a tournament on $n$ vertices with outdegrees $d_v$, the number of cyclic triangles is
$$
 \binom n3-\sum_v\binom{d_v}{2}.
$$
Each transitive triple contributes once at the vertex beating its other two. Since the outdegrees sum to $\binom n2$, the upper bound is obtained by balancing the outdegrees as equally as possible. This gives $M(n)$ above. Two side tournaments may be combined by orienting every cross-side arrow in the same direction, which makes no additional cyclic triple. This is the classical circular-triad bound of [Kendall and Babington Smith (1940)](https://doi.org/10.1093/biomet/31.3-4.324), also stated in [Govc, Levi and Smith, Theorem 2.7](https://doi.org/10.1007/s41468-021-00068-0). The geometric assertion requires an additional construction because three linear orders cannot realize an arbitrary tournament.

Any three permutations do give rational apical positions. Take the triangle $(0,0,0),(1,0,0),(0,1,0)$, choose $q_i$ equal to the one-based ranks in each permutation, put $s=q_0+q_1+q_2$, and use $(q_1/s,q_2/s,1/s)$. Every apex is on the positive side. For every pair of apices and any two base sites the four-point determinant is nonzero because the rank at the omitted base differs. Therefore two disjoint spokes cannot meet, and any pair of spokes sharing an endpoint has no overlap. Four other atoms might be coplanar, which does not affect embeddedness.

To specify the knot count, split the apices into blocks $L,H$ with sizes $a=\lfloor n/2\rfloor$, $b=\lceil n/2\rceil$. Give each block its own increasing order. The first voter puts all of $L$ before $H$, the second all of $H$ before $L$, both increasing within each block. The third voter alternates blocks beginning in $H$, and independently permutes labels in the slots of each block by $\pi_L,\pi_H$. Within a block the first two agree. Between blocks the third decides. A cyclic triple is therefore an inverted pair of same-block labels straddling one member of the other block in the third vote. Inversions between positions $i,j$ of that block straddle exactly $j-i$ members of the other. Hence the exact count is
$$
 W(\pi_L)+W(\pi_H),\qquad
 W(\pi)=\sum_{i<j,\,\pi_i>\pi_j}(j-i).
$$
In the orientation used for the coordinates above, these summands count left- and right-handed trefoils respectively. Indeed, relabel a cyclic triple as $A,B,C$ in its first vote. For a cyclic triple the other votes must be $BCA,CAB$ or $CAB,BCA$. Every realization of each strict rank profile on one side can be joined by straight interpolation of the positive-sum $q$-vectors, followed by inverse normalization, since rank inequalities and positive sums are convex. An exact representative with the votes $ABC,BCA,CAB$ gives a right-handed trefoil. Swapping the last two coordinate orders reflects the realization up to a proper motion and a renaming of the base sites, giving the opposite hand. The two-$L$ triple has second vote $CAB$ and the two-$H$ triple has $BCA$.

Write $T_j=j(j^2-1)/6$. Reversing a block's order yields $W=T_j$. For $j=0,1,2,3$ the attainable values are respectively $\{0\},\{0\},\{0,1\},\{0,1,3,4\}$. Checking the 24 permutations at $j=4$ gives every value 0 through 10. Inductively, appending the largest label leaves $W$ unchanged, while complementing every label in a permutation sends $W$ to $T_j-W$. For $j\ge5$, $2T_{j-1}-T_j=j(j-1)(j-5)/6\ge0$. The two intervals cover $[0,T_j]$. For neighbouring block sizes $a,b$, the sum of their attainable sets fills $[0,T_a+T_b]$, including the small exceptional size $3$ by the displayed sets. Finally $T_a+T_b=M(n)$. The construction thus prescribes every possible total, with no realizability assumption on abstract tournaments.

There is another way to saturate the upper bound. At odd $n=2m+1$ number sites $0,\dots,2m$. Use votes
$$
 (0,1,\dots,2m),\quad (m,m+1,\dots,2m,0,\dots,m-1),\quad
 (2m,m-1,2m-1,m-2,\dots,m+1,0,m).
$$
The majority arrow points from $i$ to $j$ when $1\le(j-i)\bmod n\le m$. For $i<j$, precisely the pairs with $j-i>m$ are reversed by both extra votes. Every site has outdegree $m$. Deleting any one site produces the balanced even case.

## A maximizer with just one trefoil hand

For $n=3^k$ index the apices by words of $k$ ternary digits. Use lexicographic orders with digit alphabets 012, 120 and 201 respectively. At the first place where two words differ, that digit decides all three votes. Each word beats exactly $\sum_{j=0}^{k-1}3^j=(n-1)/2$ others, so the maximum is reached. For a triple, pass over any common leading digits. If two next digits agree and one differs, the third word beats both or loses to both, ruling out a cycle. A cyclic triple consequently has three distinct next digits, giving precisely the single hand $ABC,BCA,CAB$ after renaming the sites. For $n=9$ there are 30 right-handed hexagons and no left-handed one. A reflection has the reverse multiset and cannot be obtained by any ambient isotopy, even permitting every graph automorphism. The odd-carousel construction at the same size attains 30 with 20 right-handed and ten left-handed trefoils. Exact rational coordinates for the [ternary drawing](data/three-pole/nine-ternary.json) and the [carousel drawing](data/three-pole/nine-carousel.json) reproduce all 504 hexagons in each drawing. Maximizing the number does not fix the embedding.

## What a chemical registration would miss

Use the base triangle $(0,0,0),(60,0,0),(0,60,0)$. At the four apices take rank orders $ABCD,BCAD,CABD$. Scale the unit-triangle recipe uniformly by 60. The H attached to apex $X$ is set to $H=X+(X-G)/5$ for the base centroid $G$. The apex is strictly inside its ligand tetrahedron with weight $5/6$ at H and $1/18$ at each base atom. The three base carbons carry no protected tetrahedral condition. The coordinates have arbitrary units and need not have chemically reasonable bond lengths or angles.

Swapping just the last two rankings preserves all labelled pairwise majority readings and all four local hands. The literal mirror has reversed local hands. It can be moved onto the swapped drawing by the proper rotation $(x,y,z)\mapsto(y,x,-z)$ and an exchange of indistinguishable base atoms. In the original drawing the sole trefoil is the numbered ring $0,3,2,5,1,4$, right-handed. In the swapped drawing the sole trefoil is $0,3,1,5,2,4$, left-handed. Thus the two formal configurations are topologically distinct mirrors even without site or isotope labels, and even when tetrahedral constraints are lifted. There is no claim of experimental enantiomerism.

Under fixed labels the original and swapped drawings have signed Simon numbers $3,1,-1,1$ on the four $K_{3,3}$ occurrences in order of their apical triples. There are no disjoint cycle pairs. A subdivided $K_5$ needs five vertices of degree at least four, while only three are available. A $K_{3,3}$ with a single subdivided edge contains an odd cycle and cannot occur in a bipartite graph. These are all possible subgraphs for the [Shinjo–Taniyama homology criterion](https://doi.org/10.1016/S0166-8641(03)00101-9). The two fixed-label embeddings are consequently spatial-graph-homologous.

The [molecular replay](../../validation/ring-chronology/check_three_pole_molecule.py) checks all bonds, the strict hydrogens, mirror correspondence, every hexagon, the four Simon numbers, and registration in RDKit 2025.09.6. No atom receives a CIP descriptor. With coordinates divided by ten before 3D perception, canonical isomeric SMILES and full Standard InChI agree across the original, swapped and mirrored records. InChI reports ambiguous centres. The common identifier is
```text
InChI=1S/C7H4/c1-5-2-6(1)3(5)7(1,2)4(5)6/h1-4H/t1-,2-,3-,4-,5?,6?,7?
```
These are observations on one coordinate model and one software pipeline, without evidence of a stable hydrocarbon or a new preferred chemical descriptor.

The Calvo hexagon classification and the tournament upper bound are established prior results. Their connection for this family, the explicit geometric realizations and the identifier example are the conclusions supported by the proofs and replays here. No priority claim is made. Both focused checks run with the Python dependencies of the six-vertex reader, with assertions enabled.
