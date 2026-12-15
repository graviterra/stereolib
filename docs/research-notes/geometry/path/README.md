# Which local ring geometries fit together?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-path.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalPathResults.lean)

Research note · TetraStereo · 15 December 2026

[Lean results](../../../../TetraStereo/Combinatorics/UniversalPathResults.lean) · [Product audit](../../../../tools/ring_product_audit.py) · [Reconstruction](../../../../tools/ring_local_audit.py) · [Reproduction archive](replay.md)

**The intersections tell us where local structures must agree. The motions allowed on those intersections tell us whether agreement is possible.** A choice of alignments must return every frame to itself around every loop. This test works with arbitrary overlaps, including shared lines or single sites. On a molecular graph, all distances through three bonds have a particularly simple decomposition. The two closed neighborhoods at each bond make one fully measured piece. A single noncollinear shared triangle reduces its alignment to at most two choices.

**A local assignment can even be unique and still fail globally.** In the 72-carbon example, every one of the 72 maximal five-bond windows has exactly one way to match its hydrogen positions between two frames. Four shorter readings prove that the local assignments cannot be combined. Section 9 gives the smallest witness size for the whole family.

There is a sharp limitation on local inference. For any fixed observation radius $r\ge4$, the construction in Section 4 gives a single equilateral carbon ring with ideal tetrahedral backbone angles, $k$ independent height choices and exactly $2^{k-1}$ complete distance tables. All of them admit ideal methylene hydrogens without intersections of nonincident bonds. A different eight-carbon example loses one of its two tables when the same test is imposed. The distinction matters when asking what a local stereochemical description determines.

### What has been checked

| Result | Evidence | Limits |
| --- | --- | --- |
| Arbitrary local frames, cycle compatibility, common assembly, noncollinear binary reduction | Lean, Sections 1–2 | Exact labelled Euclidean data. Selecting gains can still require a search. |
| Divisibility certificates and three numerical lists | Lean plus independent integer products, Section 3 | Extracting planes and ordering cycles from files is external to Lean. |
| Unbounded ambiguity on simple cycles, optimal additional readings | Lean for the parabolic construction | The equilateral, tetrahedral extension and its error analysis are written proofs in Section 4. |
| Octagon classification and exact first C–H contact | Lean, Section 5 | Ideal straight segments. No assigned atomic radii. |
| Eleven coordinate fixtures, closure counts, resolution and controls | Exact computation, Sections 6–7 | The host uses an auxiliary metric. The glucan coordinates are synthetic. |
| Local hydrogen exchanges versus a common assignment | Lean for the exact octagon and general lemmas, Section 9 | The sharp witness size for the larger tetrahedral family is a written proof. |
| Total decision on rational observations with seven types of spatial request | Lean and executable guards, Section 8 | Abstract arithmetic costs. The Python counting implementation has a separate trust boundary. |

A **table** gives every labelled squared distance. It identifies translations, rotations and global reflections. A **proper-motion class** identifies only translations and proper rotations. No quotient by graph automorphisms is taken. A count allowing coincident labels is explicitly distinguished from an injective count. Ordered volume signs in this note use the supplied labels. CIP ligand ranking, persistence over time, strain, synthesis and stereochemical naming require further inputs.

## 1. A common placement from local frames

Suppose block $a$ contains labels $S_a$ with local coordinates $p_a(i)$ in real three-space. These can be unrelated coordinate frames. Choose a graph of links between blocks. Every label must occur somewhere, and the blocks carrying it must remain connected by links carrying it. For each link choose a Euclidean isometry $g_{ab}$ mapping the shared positions in frame $b$ to those in frame $a$. Traverse a link backwards using its inverse.

**Compatibility theorem.** A single placement with every specified within-block distance exists exactly when such a choice can be made with ordered product equal to the identity around every closed walk. A placement may initially have coincidences. To enforce injectivity, hands, separation or any other global predicate, keep the root poses and require that predicate on the assembled coordinates.

*Proof.* A placement gives an isometry $T_a$ from each local frame to its image, even if its points do not span space. Put $g_{ab}=T_a^{-1}T_b$. Products telescope. Conversely choose one root per component and multiply gains along paths from it. Two paths to a block give the same product because the first followed by the reverse of the second closes. A chosen absolute root pose times this product gives $T_a$. Thus $T_b=T_a g_{ab}$. Connectedness on each label now identifies all its images. Every required distance lies within a block and is preserved. Conversely the predicate on a genuine placement holds for its induced poses. For a finite graph it suffices to integrate a spanning forest and check the other edges. This tests one ordered product per fundamental cycle even when products fail to commute.

If two pose assignments $T,U$ give the same table, a single global isometry $F$ maps one labelled assembly to the other. Thus $U_a=F T_a h_a$, where $h_a$ fixes every point of block $a$. The converse follows by evaluation on each label. This is the exact rule for removing duplicate representations. See the Lean proofs for [loops](../../../../TetraStereo/Combinatorics/UniversalPathLoop.lean), [assembly and duplicates](../../../../TetraStereo/Combinatorics/UniversalPathGluing.lean) and [registration](../../../../TetraStereo/Combinatorics/UniversalPathBinary.lean).

The loop principle is standard in group synchronization. See [Gao, Brodzki and Mukherjee](https://arxiv.org/abs/1610.09051) on holonomy and [Cucuringu, Lipman and Singer](https://pmc.ncbi.nlm.nih.gov/articles/PMC3741000/) on Euclidean patch registration. Here an overlap supplies a **set** of possible gains. The same gain must serve every cycle using that link. Summarizing each cycle by one Boolean saying that some choice closes can discard exactly the dependence we need.

## 2. Why three bonds are special

Write $N[v]$ for a vertex together with its neighbors. For a symmetric graph $G$, let $G^r$ record pairs at graph distance at most $r$. For a bond $uv$, every pair in $N[u]\cup N[v]$ lies in $G^3$. Conversely a three-step path places its ends in the block of its middle bond. Shorter paths follow by repeating vertices.

Require adjacent blocks sharing center $v$ to agree on $N[v]$. This suffices even if they overlap elsewhere. A block containing $x$ through $v$ agrees there with the block $vx$, which agrees on $x$ with the star of $x$. The [Lean construction](../../../../TetraStereo/Combinatorics/UniversalPathRings.lean) includes redundant single-star blocks for this argument. It permits isolated vertices, leaves, disconnected components, arbitrary rings and arbitrary affine ranks. Each local coordinate set must realize its submitted distances. Given no such sets, local existence still needs to be decided.

**Finite reduction.** After one matching alignment, any other differs by an isometry fixing the shared points. Four affinely independent points force the identity. Three noncollinear points leave at most the identity and reflection in their plane. Test the reflection on any further shared points. A shared line or a single point can leave continuously many choices. The [stabilizer proof](../../../../TetraStereo/Combinatorics/UniversalPathStabilizer.lean) and [binary reduction](../../../../TetraStereo/Combinatorics/UniversalPathBinary.lean) separate these hypotheses from the general compatibility theorem.

For a connected framework with a known realization the product audit can use the same coordinates in every block. Its finite count requires every retained block and every star shared by two or more retained blocks to span at least a plane. It refuses instances below these ranks. Drop bonds incident to leaves. The remaining internal bonds cover all measurements unless the whole graph is a star, in which case the table is given. A leaf is carried by its parent's blocks. At each center, linking its incident blocks by a tree suffices. Contract all joins with forced equal poses. For each remaining planar block, its plane equals every incident join plane. Reflecting that block toggles all its incident bits without moving any of its points. Start a forest at all solid regions, or one arbitrary region if all are planar. Set the parent edge of each planar child to identity by its unique required flip. Contract these edges. Each rooted pose class has exactly one such representative. A residual loop on one region must have identity gain. If all blocks are planar, the common plane propagates and there is one table. This contraction and the cycle join are implemented in Python. The kernel proofs give the underlying motion and duplicate criteria.

A path on five labels illustrates why the rank condition matters. Put the sites in order at $(-1,1,0),(0,0,0),(1,0,0),(2,0,0),(3,1,0)$. Both four-site blocks are planar but their shared triple lies on the first axis. Rotating the final site about that axis preserves every three-hop distance and varies the missing endpoint distance continuously.

**A local upper bound.** Let a connected set of centers dominate the graph, so each label belongs to one of their closed stars. If every such star contains a nonflat tetrahedron, $G^3$ uniquely determines the table. Neighboring blocks are cliques, and alignment across a solid shared star is unique. More generally allow a center $b$ with exactly two neighbors $a,c$, provided some $x\in N[a]$ and $y\in N[c]$ both lie off the plane $abc$. A comparison of their sides fixes their mutual distance. Four-anchor recovery using $a,b,c,x$, then $a,b,c,y$, propagates that choice across the whole junction. Count this center only if no such tip pair is already within three bonds. With $h$ counted centers, there are at most $2^h$ tables, distinguished by one selected four-hop reading per counted center. Closure can force choices. The [solid-core](../../../../TetraStereo/Combinatorics/UniversalPathReachCore.lean) and [hinge](../../../../TetraStereo/Combinatorics/UniversalPathReachBanksCount.lean) proofs impose local rank assumptions on the reference only.

[Jordán and Tanigawa](https://egres.elte.hu/www/tr-21-05.html) characterize generic global rigidity of $G^d$ in dimension $d$. [Work on partial reflections](https://epubs.siam.org/doi/10.1137/23M157065X) also addresses which distances survive all realizations of generic frameworks. Our instance tests use the actual overlap ranks and products. The special coordinates in Sections 4–7 make the distinction between generic and individual frameworks essential. We make no historical priority claim.

## 3. Deciding a cycle by divisibility

Let a selected reflection act in the plane through $o$ with nonzero normal $n$. For integer inputs, its homogeneous matrix is

$$
 R=\frac{(n\cdot n) I_4-2(n,0)(n,-n\cdot o)^{\mathsf T}}{n\cdot n}.
$$

Divide the integer numerator by the gcd of all its entries. Its final diagonal entry is now the least positive common denominator $d$. For an invertible rational matrix in general use the lcm of its denominator and its inverse's denominator. This agrees with $d$ for an involution. Then $d(I)=1,\ d(A^{-1})=d(A)$ and $d(AB)\mid d(A)d(B)$.

**Exclusion.** In a closing subword, isolate a selected factor by moving the prefix and suffix to the other side. Its denominator divides the product of all the other selected denominators. Hence a factor failing this test even against all the other available positions cannot be selected. Delete it from every cycle containing that edge and repeat. If $P$ is the product of the currently available denominators on one cycle, the test for deletion at $i$ is $d_i^2\nmid P$. It needs no integer factorization.

**Distinct products.** If two ordered subwords give the same product, append the inverse of one to the other. An index on which the words differ occurs once. Every other index occurs at most twice. Thus

$$
 d_i \mid \left(\prod_{j\ne i}d_j\right)^2
$$

at any differing index. Failure for every index certifies all $2^k$ products distinct. The exponent two matters. If the first and last differences are distinct positions $i,j$, cancel the common prefix and suffix first. Writing $W$ for the product of the strictly interior denominators gives the sharper necessary conditions $d_i\mid d_jW^2$ and $d_j\mid d_iW^2$. A lone difference needs denominator one. Passing a divisibility test never establishes equality of motions.

The [matrix lemmas](../../../../TetraStereo/Combinatorics/UniversalPathDenominatorMatrix.lean), [interval test](../../../../TetraStereo/Combinatorics/UniversalPathDenominatorInterval.lean), [parallel elimination](../../../../TetraStereo/Combinatorics/UniversalPathDenominatorEliminate.lean) and [three lists](../../../../TetraStereo/Combinatorics/UniversalPathDenominatorReplay.lean) are checked in Lean. The lists prove conditional statements about gains having those denominators. The [Python audit](../../../../tools/ring_product_audit.py) extracts each list from the input, also multiplies all products on small cycles, and joins closing words on their shared bits. It forgets bits after their last occurrence. Each bridge outside all basis cycles supplies a free bit after the planar correction. The computation returns an explicit refusal if the residual search exceeds its budget.

**Why distinct products can be typical.** Here is a written argument over unconstrained point coordinates. Fix an ordered list of planes defined by distinct unordered triples of labels. Different subwords give different rational maps. Otherwise pick a triple used by just one subword. Put its three labels at distinct collinear points, choosing all other sites to keep every other triple noncollinear. Move the third point slightly off the line in either of two independent normal directions. All other reflections have the same limits on both approaches. The chosen reflection has different limits. Cancelling the invertible limiting prefix and suffix contradicts equality. After clearing denominators every collision thus lies in a proper algebraic exceptional set. A finite union still has a generic complement. This argument does not assert genericity within the space of fixed bond angles or with repeated plane triples.

## 4. An arbitrarily large hidden choice on one ring

### 4.1 The kernel-checked family

Fix $r\ge4$ and $k\ge1$. Put $N=(r+1)k$ labels in cyclic order with coordinates $(i,i^2,z_i)$, indexed from zero. At the last label of each block of $r+1$ use height one, elsewhere zero. Distinct lifted labels never see each other in $G^r$. The first three planar labels register the base. Every subsequent planar label sees three earlier, noncollinear planar labels within four bonds. Subtracting three squared sphere equations fixes the projection and the required zero height fixes the point. Every lift sees three planar anchors, giving exactly two heights.

Any pair of lift labels reads their relative sign. Reversing all signs preserves every distance. Exactly $2^{k-1}$ complete tables occur. On any successful adaptive transcript the queried lift pairs must connect the lift labels, since otherwise one component can flip without changing any answer. A spanning tree attains the minimum of $k-1$ additional readings. Each table has an injective realization with every edge separated from every disjoint chord by the supporting line in projection. See [count and optimality](../../../../TetraStereo/Combinatorics/UniversalPathTranscriptRing.lean) and [separation](../../../../TetraStereo/Combinatorics/UniversalPathTranscriptClear.lean).

There is also a worst-case statement for any finite label set. If both directions of even one off-diagonal pair are missing, put all other labels in a plane and give the two distinguished labels nonzero heights over distinct planar projections. Reversing one changes just the missing pair. Hence only complete pair coverage determines every injective placement without geometric hypotheses. See [the universal coverage theorem](../../../../TetraStereo/Combinatorics/UniversalPathTranscriptLift.lean).

### 4.2 Equal lengths and tetrahedral angles

**Written theorem.** For any integers $r\ge4$, $m=\lfloor r/2\rfloor$, $k\ge12$, there is a noncrossing ring with $2k(m+1)$ unit bonds, all interior angles $\arccos(-1/3)$, exactly $2^{k-1}$ labelled tables at the same $G^r$ carbon readings and optimal additional query count $k-1$. Every assignment admits the straight-bond hydrogen completion in Section 4.3.

Set $\alpha=\arccos(1/3),\ \delta=\alpha/2,\ s=\cos\delta=\sqrt{2/3},\ t=\sin\delta=1/\sqrt3,\ \phi=\pi/k,\ \beta=\delta+\phi$. In the horizontal plane take unit $e_j$ at clockwise angle $2j\phi$ and $g_j$ at clockwise angle $(2j+1)\phi$. Write $n_v$ for $v$ turned counterclockwise by a right angle. Define

$$
 y=\frac{1/3-s\cos\beta}{\sin\beta}, \qquad H=\sqrt{t^2-y^2}.
$$

Since $\cos(\alpha+\phi)<1/3<\cos\phi$, we have $-t<y<t$. From $A_j$, take $m$ repetitions of the two successive steps $s e_j-t n_{e_j}, s e_j+t n_{e_j}$. Finish the cell with

$$
 s g_j+(y n_{g_j}+\sigma_j H\hat z),\qquad
 s g_j-(y n_{g_j}+\sigma_j H\hat z),\qquad \sigma_j\in\{-1,1\}.
$$

Every step is unit. The dot of consecutive forward steps is $s^2-t^2=1/3$ within a side and across a lift. At either junction it is $s\cos\beta+y\sin\beta=1/3$. Thus the interior angles have the stated value. The displacement $2s(m e_j+g_j)=L u_j$ is independent of sign, with $u_j$ unit. The displacements rotate uniformly through a full turn and sum to zero. The $A_j$ form a regular clockwise polygon.

**No crossings.** Let $M=m+1$, $O$ be the center and $R=L\cot\phi/2$ the apothem. For any point $P$ along the projected cell,

$$
 P-O=R n_{u_j}+v,\qquad |v|\le M,\qquad
 R\ge s M\cos(\phi/2)\cot\phi>2M .
$$

The first bound on $v$ follows by averaging path lengths to the two cell endpoints. Project the displacement on the bisector to obtain the bound on $R$. Every projected step $D$ has length at most one and $D\cdot u_j\ge\cos\beta>1/2$. Thus $\det(P-O,D)<-R/2+M<0$. Polar angle decreases strictly, and the cell lies in one open half-plane through the center. It stays in its own sector between its endpoint rays. These sectors have disjoint interiors.

**Exhaustion.** Removing the lifts leaves noncollinear consecutive planar triples. Forward turns have magnitude $\alpha$ within zigzags and $\beta$ at a shortened gap. Any four successive planar labels span at most four bonds. Register the planar sequence as in Section 4.1, starting at $A_0$. Each lift also sees its three incoming planar anchors. Only its height sign remains. The separation of successive lifts is $2m+2>r$, so every choice survives. Their squared distances differ by $4H^2$ according to sign parity. The same count and adaptive lower bound apply.

### 4.3 Restoring all ideal methylene hydrogens

Use length $\rho\in(0,4/5]$ for every C–H bond in units of C–C length. For the two neighboring unit vectors $u,v$ directed away from a carbon, the two remaining unit directions are
$$
 -(u+v)/2 \ \pm\ (\sqrt3/2)(u\times v).
$$
Lean uses C–C length $\sqrt{3/2}$. On dividing the resulting arms by this scale, its cross-product coefficient becomes $(1/\sqrt2)\sqrt{3/2}=\sqrt3/2$. The six pairwise dots of the four unit directions are $-1/3$.

All nonadjacent carbon pairs have distance at least $\sqrt{8/3}$. At two bonds this follows from the angle. At three bonds projection on the middle step gives $5/3$. For larger cyclic separation in one cell or consecutive cells, project the intervening steps onto $g_j$ of the first cell. Side steps contribute at least $\cos\beta$, and gap steps at least $s\cos(2\phi)-t\sin(2\phi)\ge1/\sqrt{2}-1/(2\sqrt3)$. Four times the smaller bound exceeds $\sqrt{8/3}$. For nonconsecutive cells the angular gap is at least $2\phi$, giving a chord bound $2(R-M)\sin\phi \ge sM\cos(\phi/2)\cos\phi>2$.

Consequently arms from nonneighbors stay at least $\sqrt{8/3}-2\rho$ apart. Arms at adjacent centers point outwards along their common bond and stay at least one unit apart. For a unit segment with endpoints at distances at least one from a point, the squared distance at parameter $u$ is the interpolation of the endpoint squares minus $u(1-u)$. Hence a carbon stays at least $\sqrt3/2$ from a nonincident carbon bond. Applying the same identity twice bounds the distance between nonincident carbon bonds by $1/\sqrt2$ from below. A uniform positive clearance for every nonincident pair is therefore

$$
 \min\{1/\sqrt2,\ \sqrt3/2-\rho,\ 1,\ \sqrt{8/3}-2\rho\}.
$$

Incident segments have distinct directions. This proves geometric separation of all the bonds, without imposing van der Waals radii. **The local readings in this theorem are carbon readings.** If all labelled hydrogens are measured through three bonds too, the carbon centers form a connected dominating set of solid stars. Section 2 then gives uniqueness for each such dataset.

### 4.4 Two equally short experiments with very different tolerances

Keep the local data exact. The projected lifts form a regular polygon with spacing $D=2s(m+\cos\phi)+2y\sin\phi$, by summing from one lift through the intervening side to the next. At cyclic separation $q$ their projected distance is $d_q=D\sin(q\phi)/\sin\phi$. The two possible ordinary distances differ by

$$
 \Delta(d_q)=\sqrt{d_q^2+4H^2}-d_q .
$$

Under independent closed errors at most $\epsilon$, a reading reliably determines parity exactly if $\Delta>2\epsilon$. A connected graph of reliable pairs suffices. Otherwise flip a component and answer every ambiguous pair with its midpoint. This also defeats adaptive policies on the resulting transcript. The [closed-interval separation lemma](../../../../TetraStereo/Combinatorics/UniversalPathTranscript.lean) makes strictness at the threshold explicit.

Since $\Delta$ decreases with distance, $k-1$ consecutive lift pairs attain the best possible uniform error supremum, $\Delta(D)/2$. No number of queries works at or above it. For fixed $m$, $y=-t+2s\phi+O(\phi^2)$, $H^2=4st\phi+O(\phi^2)$ and $D\to2s(m+1)$. The optimum is $2\pi/(\sqrt3(m+1)k)+O(k^{-2})$. A star also uses $k-1$ queries, but its farthest pair tolerates only order $k^{-2}$. For errors on **squared** lengths, every pair has the same supremum $2H^2$.

| $r$ | $k$ | Carbons | Tables | Consecutive supremum | Star supremum |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 12 | 72 | 2,048 | 0.057227 | 0.014979 |
| 8 | 24 | 240 | 8,388,608 | 0.022270 | 0.002915 |
| 20 | 48 | 1,056 | 140,737,488,355,328 | 0.005843 | 0.000382 |

The [numerical control](../../../../tools/ring_tetrahedral_audit.py) generates the coordinates and checks local geometry and margins. Reported suprema are rounded. For a guaranteed tolerance use the strict inequality with the exact formula. The table counts use the proof above. The program does not enumerate $2^{47}$ tables.

## 5. When adding hydrogen eliminates the ambiguity

A separate eight-site example has no flat consecutive quadruple. Reset notation to $s=1/\sqrt2,\ a=3/2-s,\ b=1+s,\ h=\sqrt{s-1/4}$. In cyclic order put

$$
 (a,0,h),\ (1,1,0),\ (0,b,0),\ (-1,1,0),\
 (-a,0,\pm h),\ (-1,-1,0),\ (0,-b,0),\ (1,-1,0).
$$

All edges have squared length $3/2$, all two-step distances are two, and all bond angles have cosine $-1/3$. The four three-hop distances involving either lift are preserved by its sign change, as are all other measured pairs. Only the opposite pair $0,4$ changes. Its squared length is $11-6\sqrt2$ at equal heights and $10-4\sqrt2$ at opposite heights.

The [exhaustion proof](../../../../TetraStereo/Combinatorics/UniversalPathCycleTables.lean) forces the remaining three diameters using two triangles per diameter, then bounds the last one by two possibilities, both attained. There are [four labelled proper-motion classes](../../../../TetraStereo/Combinatorics/UniversalPathCycleShapes.lean). A sign on one ordered consecutive tetrahedron never suffices. [Two signs](../../../../TetraStereo/Combinatorics/UniversalPathCycleHands.lean) suffice exactly when one window contains site 0 and the other contains site 4. A chemical symmetry quotient could identify further classes.

Let $\rho$ be the C–H/C–C length ratio. Use the two remaining tetrahedral directions at each carbon. At equal heights the inward arms from 0 and 4 have matching height at matching parameters and mirror-image first coordinates. At their tips these coordinates are

$$
 \pm\big[a-\rho(1-a+2sh)\big].
$$

Their first contact occurs at $\rho_* = a/(1-a+2sh)\approx0.68161779$. At equality the hydrogens coincide. Above it the segments intersect even though the tips move apart again. An endpoint-only test misses that crossing.

For $0<\rho\le4/5$ the [Lean selection theorem](../../../../TetraStereo/Combinatorics/UniversalPathDecoration.lean) gives the complete criterion for any realization of these short readings. All nonincident C–C and C–H segments, including C–H against C–H, are disjoint exactly when the table is the opposite-height one **or** $\rho<\rho_*$. [Uniqueness of the two ideal directions](../../../../TetraStereo/Combinatorics/UniversalPathHydrogen.lean) removes arbitrary hydrogen ordering. [The remaining bonds](../../../../TetraStereo/Combinatorics/UniversalPathArms.lean) are controlled by interpolation, outward projections and distance lower bounds. At the illustrative ratio $109/154$ only the longer table survives.

This example fixes additional three-hop data and ideal angles. [Martin and colleagues](https://www3.ams.stonybrook.edu/~coutsias/papers/JCPSA613223234115_1.pdf#page=3) study a cyclooctane conformational space with a fixed $115^\circ$ bond angle. The problems differ. These two tables do not classify the conformations of physical cyclooctane.

## 6. What the sugar fixtures show

Two independent routes start with the same integer input. The [local reconstruction audit](../../../../tools/ring_local_audit.py) recovers missing distances, with an exact test of which side choices survive. The [product audit](../../../../tools/ring_product_audit.py) starts from the supplied realization and directly counts all tables of its $G^3$, including possible remote coincident sites. The first audit separately establishes distinctness of labels in every surviving table. Their counts agree.

| Framework | Labels | Measured pairs through three bonds | Tables | Minimum further pairs |
| --- | ---: | ---: | ---: | ---: |
| Linear 12-mer, all sites | 255 | 1,515 | 2,048 | 1 |
| Linear 12-mer, heavy sites | 133 | 631 | 2,048 | 1 |
| Branched 12-mer, all sites | 255 | 1,515 | 2,048 | 2 |
| Branched 12-mer, heavy sites | 133 | 630 | 4,096 | 2 |
| Cyclodextrin host, auxiliary metric | 77 | 371 | 1 | 0 |
| Glucopyranose ring | 6 | 15 | 1 | 0 |
| Fructofuranose ring | 5 | 10 | 1 | 0 |

The first four rows each represent two coordinate sets. All four reconstruction methods together verified 670,412 unordered pairs including repeats. For a 255-label input the two sparse methods read 1,010 distances within four bonds, or 759 within three plus 251 side comparisons. Both retained all 266 bonds. Neither sparse plan is asserted to minimize readings for that fixture.

**What varies.** For each active separating two-neighbor center, removing its pivot triple separates the moving side from the fixed side. Pairs spanning the cut off the triple have graph distance at least four. Reflecting the moving side preserves the short readings and toggles the side comparison across that triple. The audit checks the marker supports, applies reflections from leaves inwards so later planes remain fixed, and checks distinctness using disjoint label image sets modulo $2^{61}-1$. Distinct residues certify distinct rational coordinates when all divisors are invertible. To bound the count from above, normalize any competitor to the reference cut signs by the same involutions. Intermediate remote coincidences are allowed. The remaining local inference fixes the whole table, and reversing the normalization recovers at most one table per word.

In the host there are seven candidate joins around a cycle. In the order $47,25,2,14,35,57,69$ all seven fail the denominator test for participation in a closing word. In fact all 128 products differ. The independent distance calculation rejects 127 alternatives. The two small rings already have complete three-hop readings. Their 64 and 32 distinct products are useful controls.

**One precise observation can read many signs.** On the linear inputs the single zero-based pair $(121,0)$, 57 hops apart, distinguishes all 2,048 words. For the branched inputs $(76,121)$ and $(76,0)$, 42 and 37 hops apart, suffice. Ordered residue vectors are distinct across all words. Conversely, there are two or three disjoint terminal supports respectively. An adaptive transcript leaving a support untouched cannot distinguish reflection of that end. Each reading touches at most two supports, giving the matching lower bounds. The [transcript proof](../../../../TetraStereo/Combinatorics/UniversalPathTranscript.lean) is general. Verifying the disjoint supports and the separating pairs for these files is computational.

**Exact identification can be fragile.** The [resolution audit](../../../../tools/ring_resolution_audit.py) independently propagates rational coordinates and checks the word-ordered residues. For the first linear input, words 423 and 927 have readings separated by between $5.732$ and $5.734$ billionths of an ångström. The closest other reading to word zero is about $0.00195739$ Å away. Rounding to $0.0001$ Å produces 2,038 distinct bins, and rounding to $0.01$ Å gives 1,317. These calculations keep the base readings exact. No precision of the source coordinates beyond the stored integers is implied.

**Provenance.** The linear and branched glucans are the earlier synthetic all-views structures, stored in units of $10^{-4}$ Å. The two small rings use the Cartesian columns in [Cremer and Pople, Table I](https://s3.smu.edu/dedman/catco/publications/pdf/JACS_97_1354_1975.pdf#page=4), from [Brown and Levy's sucrose refinement](https://doi.org/10.1107/S0567740873003353). For the host we use major positions from [Seidel and Koleva, β-cyclodextrin 10.41-hydrate](https://journals.iucr.org/e/issues/2009/12/00/tk2569/). The stored fractional coordinates scaled by $10^7$ are treated as Cartesian triples here. This auxiliary Euclidean metric does **not** model the crystal unit cell. All eleven inputs and their hashes are included for reproduction.

## 7. Adversarial controls

The [control suite](../../../../tools/ring_product_controls.py) includes seeded integer cycles of lengths 16 through 512. The strong divisibility test separates all subwords in each, without multiplying a nonempty word. With heights at every fourth label of the parabolic construction, the 8- and 12-cycles instead give 240 of 256 and 3,600 of 4,096 distinct products. Two and four words close, respectively.

An independent case uses orthogonal unit grid steps. Prescribe cyclic one-, two- and three-hop squared distances $1,2,3$ on $6k$ labels. Consecutive pairs of steps are perpendicular and the third reading makes every consecutive triple orthonormal. After setting the first three forward directions to $+x,+y,+z$, the axes must repeat, with a sign choice at each step. Closure requires exactly $k$ positive steps on each axis. Hence the number of labelled tables allowing coincidences is

$$
 \binom{2k-1}{k-1}^{\!3}.
$$

Different normalized sign words give different tables because the first four sites fix the frame. For an injective reference, the reflecting planes are perpendicular to the successive missing axes. On each axis the cyclic mirror levels $c_j$ have successive differences $\delta_j=\pm1$. Reflections on different axes commute. On one axis, writing $\alpha_j=\pm1$ for the slope at each optional reflection, the product has slope $\prod_j\alpha_j$ and sends $c_1$ to $c_1+\sum_j(\alpha_1\cdots\alpha_j)\delta_j$. At fixed final slope the first $2k-1$ cumulative signs are independent. The sum takes $2k$ distinct values, hence $(4k)^3$ distinct products in three dimensions. This formula is a written calculation.

| Labels | Closed tables | Injective tables |
| ---: | ---: | ---: |
| 6 | 1 | 1 |
| 12 | 27 | 2 |
| 18 | 1,000 | 81 |
| 24 | 42,875 | 1,516 |

The 12-site control gives 512 distinct products from 4,096 words. Of its 27 closed tables, one uses six distinct points, six use nine, six use ten, twelve use eleven and only two use twelve. This example shows why closure and injectivity are separate tests. See [Liberti and colleagues](https://arxiv.org/abs/1010.1834) on probability-one powers of two in discretizable distance geometry and [Abud and colleagues](https://www.sciencedirect.com/science/article/pii/S0166218X24000891) on exceptional counting behavior. The orthogonal steps are a mathematical control, without a molecular angle interpretation.

## 8. Recovery, execution and scope

**Propagation.** In a five-by-five rectangle of squared distances, four row anchors and four column anchors can be disjoint. Double differencing gives a mixed Gram matrix. Its three-by-three determinant is the product of the two oriented base volumes. If nonzero, the other 24 entries fix the missing corner by the rank-three relation, with no need for within-base distances. [Lean proof](../../../../TetraStereo/Combinatorics/UniversalPathMixed.lean).

For the special case of the same four anchors on both sides, one simultaneous pass along a path expands radius $w\ge3$ to $2w-3$ when the required anchor quadruples are available and solid. Starting at four gives $3+2^t$ after $t$ passes. On a bare path this is [sharp for the synchronous common-four rule](../../../../TetraStereo/Combinatorics/UniversalPathReachSharp.lean), and starting at three stalls. Mixed rectangles, triangles and sequential reuse are different algorithms.

A connected order with distinct labels and every quadruple affinely independent admits $4n-10$ selected readings through four bonds for $n\ge4$. This selection includes every earlier neighbor whenever the current vertex has at most four of them. Another design uses $3n-6$ distances through three bonds plus $n-4$ relative comparisons. The [sparse proofs](../../../../TetraStereo/Combinatorics/UniversalPathReachGeometry.lean) also allow the weaker, plan-specific rank assumptions. For three anchors the unknown squared distance satisfies $(d-\mu)^2=\sigma$. Distinct centers from two predictions determine the sole possible $d$ by subtraction. A supplied and verified root gives the other by $2\mu-d$. An invalid hint leaves the observations intact. See [quadratics](../../../../TetraStereo/Combinatorics/UniversalPathQuadratic.lean) and [guarded branching](../../../../TetraStereo/Combinatorics/UniversalPathFork.lean).

**Total decision.** The [metered evaluator](../../../../TetraStereo/Combinatorics/UniversalPathProgram.lean) accepts arbitrary indexed rational observations of squared distances and a list of constraints on bonds, nonbonded lengths, dot products, bends, ordered hands, alkene geometry and segment disjointness. It preserves the supplied entries, including contradictory ones. It uses the existing exact decision with real elimination as the final fallback. [The bridge](../../../../TetraStereo/Combinatorics/UniversalPathDecision.lean) proves equivalence to one injective real placement and, for checked three-hop charts, to a compatible assembly satisfying every remaining observation and request. With missing local data the charts must also be chosen. The [22 executable guards](../../../../TetraStereo/Combinatorics/UniversalPathReplay.lean) exercise rectangular inference, distinct-center intersection, both branches, stale hints, missing and contradictory entries and verdicts.

The cost measure charges indexed access and fixed-size rational instruction templates in the project's arithmetic model. For $n>0$, $m$ requests and $J$ submitted rectangular instructions repeated $t$ times, the [coverage hypothesis](../../../../TetraStereo/Combinatorics/UniversalPathTape.lean) requires all four-hop entries and suitable walks of length at most $3+2^t$ with measured nonsingular interior bases and the relevant schedule coverage. It gives a decision bound of

$$
 1712n^2+215n+4m+50+t(2J+2).
$$

For a branching schedule of length $L$ with $f$ fork instructions, if every reached leaf has a full table, the bound is

$$
 2n^2+2n+2+2^f\big(\mathrm{fastCost}(n,m)+4+3L\big).
$$

Without those premises the proved recursive bound charges the actual leaf decision including its fallback. The proofs do not meter finding schedules, coefficient bit lengths, compiler behavior, allocation, floating-point error or the independent Python algorithms. The physical interpretation of a list of geometric constraints remains an external modeling choice. Nothing here supplies a universal test of chemical stability or completes IUPAC ring nomenclature.

## 9. Unique local hydrogen assignments that cannot be combined

**When is a local hydrogen exchange meaningful?** Fix the carbon labels and allow an independent transposition of the two hydrogen labels on each methylene carbon. A local comparison may choose these transpositions separately in each window. A global comparison must use one choice per carbon across the entire ring. The two questions have different answers even when **each maximal window has a unique assignment**.

A window of diameter $d$ means any set of atoms whose pairwise bond-graph distances are at most $d$. Its data consist of all within-window distances. Comparisons here allow reflection, preserve carbon labels and associate every hydrogen with its own parent.

### 9.1 Exact result for the tetrahedral family

Let $S=2m+2$ be the lift spacing in Section 4. Compare any two sign words that give different carbon tables, so their pointwise reversal bits $\delta_j$ are not all equal. After adding both ideal hydrogens per carbon, with $0<\rho\le4/5$, the following statements hold.

| Maximum measured bond distance $d$ | Independent local matches | One common assignment |
| --- | --- | --- |
| 1 or 2 | All pass | Every exchange works |
| $3\le d<S-1$ | All pass | Impossible |
| $d=S-1$ | Every maximal window has a unique match | Impossible |
| $d\ge S$ | Some window fails already on carbons | Impossible |

*Local existence.* The coordinates of a carbon depend on that site alone. A hydrogen uses its parent and the two adjacent carbons. For distinct atoms at most $d$ steps apart, replacing a hydrogen endpoint by either of its parent's carbon neighbors still costs at most $d$ steps. A single hydrogen uses a set of diameter two. Thus for $2\le d<S$ the union of the supports contains at most one lift. The two carbon patches agree directly or by reflection through the horizontal plane. Reflection reverses the orientation of the cross product in the hydrogen formula, exchanging the two arms on every affected star. One common exchange bit **within the patch** suffices. At diameter two, bond lengths and the common tetrahedral angle alone fix all readings.

*Uniqueness at the largest passing diameter.* In a cycle of length $N>3d$, a set of carbon sites of cyclic diameter at most $d$ lies on one arc of $d$ edges. To see this, measure signed offsets from a chosen site using $[-d,d]$. A spread greater than $d$ would put the two extreme sites more than $d$ apart in both directions. A maximal window therefore contains all $d+1$ carbons on such an arc and both hydrogens on each interior carbon. The support condition puts every window in one of these sets. Conversely every such set has diameter $d$. When $d=S-1$ it contains exactly one lift and at least three noncollinear planar carbons. These carbons fix the whole isometry. Each included hydrogen position is determined uniquely by its distances to four independent carbons. Thus the exchange on every included parent must equal the reversal bit of the window's lift.

*Global disagreement.* At three bonds a common assignment would identify the complete carbon table by the solid-star criterion. Here is an explicit conflict that also proves inclusion-minimality for a selected list of readings. Take consecutive lifts with unequal reversal bits. Number the intervening carbons from 0 to $S$, including these lifts. Select one hydrogen on each parent $2,3,\ldots,S-2$. Read the distances along the chain

$$
 C_0,\ H_2,\ H_3,\ldots,H_{S-2},\ C_S.
$$

Every link spans exactly three bonds. The indicated hydrogen parents and their two neighbors are planar. Their two arms differ solely by the sign of a nonzero height. At the endpoints the bit is prescribed by the carbon reversal. At interior positions it is the free exchange bit. On a link with heights $z_i,z_{i+1}$, unequal bits change the squared distance by $4|z_i z_{i+1}|$. Equal bits preserve it. The chain of $S-2$ equations thus requires incompatible endpoint bits to agree. Delete any one equation and assign constant bits on each remaining side. This gives an inclusion-minimal conflict of unbounded length, even though every equation involves just two sites at three bonds. With separate squared-distance error budgets the chain can be matched exactly when some link's budget reaches its change. This last criterion concerns the selected chain alone. Finally for $d\ge S$, at least one consecutive lift pair itself has different distances.

**Formal scope.** Lean checks [support projection and local exchange](../../../../TetraStereo/Combinatorics/UniversalPathExchangeGraph.lean), [uniqueness with four fixed anchors](../../../../TetraStereo/Combinatorics/UniversalPathExchangeUnique.lean), [global rigidity](../../../../TetraStereo/Combinatorics/UniversalPathHydrogenCore.lean) and [the chain and its sharp budget](../../../../TetraStereo/Combinatorics/UniversalPathExchangeChain.lean). The trigonometric realization and cyclic-window specialization above are written proofs. The [eight-carbon instance](../../../../TetraStereo/Combinatorics/UniversalPathExchangeRing.lean) checks both sides of the local versus global distinction end to end in Lean. For that smaller example use $0<\rho<\rho_*$ and $\rho\le4/5$ to keep both completions noncrossing. Every diameter-three patch matches after a local exchange, yet no fixed assignment works.

### 9.2 Two explicit 216-atom frames

The [exchange replay](../../../../tools/ring_exchange_audit.py) uses $r=4,k=12$ and illustrative lengths 1.54 Å and 1.09 Å. Both frames have 72 carbons and 144 hydrogens. The second reverses only carbon 5 of the all-positive lift word. Atom indices start at zero. Carbon $i$ bears hydrogens $72+2i$ and $73+2i$. The first follows the normal defined by predecessor cross successor.

| Atom pair | Requirement for the second frame to match the first |
| --- | --- |
| 5, 86 | Exchange at carbon 7 |
| 86, 88 | Same exchange at 7 and 8 |
| 88, 90 | Same exchange at 8 and 9 |
| 11, 90 | Keep the labels at carbon 9 |

Every proper subset has a solution. On these four readings alone the minimum possible maximum discrepancy is approximately 0.516445 Å. On **all** readings through three, four and five bonds the respective numerical minima are approximately 0.571012, 0.574266 and 0.723512 Å. The replay bounds them below by optimizing over a subset involving seven exchange variables and above by one complete assignment. The bounds agree to the reported tolerance. These compare two fixed coordinate frames after relabeling. They do not bound the discrepancy after geometry optimization.

All 288 carbon readings through four bonds agree. Each of the 72 maximal five-bond windows contains 14 atoms and has one match. Six require exchanges. At six bonds the windows starting at carbons 5 and 71 fail. The nearest hydrogens on different parents are approximately 1.949194 Å apart in both frames. These numbers describe the constructed geometry. The exchange test has no temperature, spectroscopy or energy model.

Run `python3 -B tools/ring_exchange_audit.py --xyz` for the two coordinate frames. The archive also contains the exact command output. Displayed decimals are rounded. Its archived reports distinguish the analytic proof, kernel checks and numerical comparisons.

### 9.3 The smallest possible witness

The conflict above is actually shortest among **all** contradictory subsets of the available pair readings through three bonds. More generally for $3\le d<S$ the minimum number is

$$
 T_d=\left\lceil\frac{S-2}{d-2}\right\rceil .
$$

*Lower bound.* Ignore carbon-only observations, which always agree at this radius. Make each remaining pair observation a vertex. Link two whenever both mention a hydrogen of the same parent, regardless of which hydrogen. An observation's support contains at most one lift. When it contains one, tag it with that lift's reversal bit. A constant exchange equal to this bit at all the observation's parents satisfies it. An untagged observation is satisfied by either constant choice. Thus if every component has at most one tag value, pick a constant per component. The assignments are consistent since different components share no parent variable.

A contradiction consequently requires a simple path of $t\ge2$ observations between opposite tags. Choose a shared hydrogen parent for each successive pair of observations. The first lift is at most $d-1$ carbon steps from the first shared parent. It is either a carbon endpoint or within one carbon step of a hydrogen parent, and two hydrogen parents in one observation are separated by at most $d-2$ steps. The same bound applies at the other end. Every interior observation advances by at most $d-2$ between shared parents, including the possibility of zero advance. Distinct lifts are at least $S$ steps apart. Hence $S\le2(d-1)+(t-2)(d-2)=t(d-2)+2$.

*Attainment.* Partition $S-2$ into $T_d$ positive integers of size at most $d-2$. Increase the first and last by one. These lengths span $S$ carbon steps between adjacent lifts with different reversal bits. Place a hydrogen reading site at each intermediate parent. All are between offsets 2 and $S-2$, so each has a planar neighbor triple. Including the terminal hydrogen bonds, every consecutive pair is at most $d$ hops apart. The unequal endpoint bits force a disagreement by the same chain calculation. In the 72-carbon case this gives four observations at three hops and two observations at four or five hops. At six hops a single carbon pair suffices. This cardinality argument is a written proof. The Lean chain result covers deletion of any one link and the error threshold on the specified chain.

### 9.4 The price of recovering the whole carbon table

Suppose the family is known and an instrument supplies exact individual distances through $d$ bonds with $3\le d<S$. Each pair of hydrogens has an unknown but globally fixed labeling. Among the $2^{k-1}$ carbon tables, the exact number of these readings needed in the worst case is

$$
 (k-1)T_d=(k-1)\left\lceil\frac{S-2}{d-2}\right\rceil.
$$

This written bound holds on every successful adaptive transcript. For the 72-carbon construction it gives 44 readings at three hops and 22 at four or five hops, compared with 11 unrestricted carbon-pair readings.

For the lower bound, make a cycle of binary changes to a given realization. Use one vertex at each lift to represent reversing its carbon height and swapping the hydrogen labels on that carbon and both immediate neighbors. Every remaining parent has its own vertex, representing just its hydrogen exchange. The latter parents have planar triples. Each vertex acts on its assigned atoms by vertical reflection, since hydrogen labels compensate for reversal of the cross product. Planar carbons stay fixed. Consecutive lift vertices on this cycle are $S-2$ edges apart.

A reading can involve at most two of these vertices. Their distance on this cycle is at most $d-2$. Two hydrogen parents can be at most $d-2$ carbon steps apart. A lifted carbon can read a hydrogen only within $d-1$ carbon steps, and the first of these steps stays within its own vertex. Two lifted carbons cannot be read together. Connect the two vertices whenever they occur in one reading. Equal changes within each queried component preserve the transcript because both positions reflect together or one lies in the fixed plane. If lift vertices are disconnected, reverse one component containing some but not all lifts. Its carbon table differs, an indistinguishable alternative even for an adaptive policy. Order the vertices of a component containing all lifts around the cycle. At most one gap between its successive vertices can exceed $d-2$, since two larger gaps would disconnect it. At least $k-1$ of the intervals between consecutive lifts therefore contain at least $T_d-1$ intermediate vertices each. Together with the $k$ lifts this requires at least $k+(k-1)(T_d-1)-1=(k-1)T_d$ edges.

For the upper bound take the chains in Section 9.3 on $k-1$ consecutive gaps. The same hydrogen label is used on both sides of each intermediate position. Known magnitudes and projections convert each distance into relative height parity. Multiplying along a chain cancels each intermediate sign twice, so the endpoint comparison is independent of the unknown labels. The resulting $k-1$ comparisons recover the carbon table.
