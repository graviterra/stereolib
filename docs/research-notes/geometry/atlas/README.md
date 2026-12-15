# When do local ring geometries fit one structure?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-atlas.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalAtlasResults.lean)

Research note · TetraStereo · 15 December 2026

[Lean results](../../../../TetraStereo/Combinatorics/UniversalAtlasResults.lean) · [Coordinate audit](../../../../tools/ring_atlas_audit.py) · [Reproduction archive](replay.md)

## The finding

**Five labels suffice in three dimensions if the local tests share both squared distances and tetrahedral orientations. Four can fail.** The same five-label test works for fused, bridged, spiro and disconnected systems. There is no choice of a ring basis in the theorem.

For finite systems the information shared by the tests determines the sharp worst-case size.

| Data shared by every restriction | What gets checked | Labels needed |
| --- | --- | ---: |
| Complete squared distances | Metric realization, including any of the six reflection-invariant predicates | 6 |
| Complete squared distances and the given absolute hands | All seven predicates, each imposed when its labels are present | 8 |
| Complete squared distances and one common sign assignment on **all** ordered quadruples | All seven predicates and those signs | 5 |

Here a hand is a strict orientation of a specified ordered tetrahedron. A shared auxiliary sign may refer to four atoms with no chemical center between them. This distinction explains the apparent paradox in the table. Two distant hands can have disjoint supports. A sequence of intermediate tetrahedra can carry the choice of orientation from one to the other through tests involving just five labels.

For partial observations, **one common completion must exist**. Independently choosing the missing distances in each test changes the question. The theorem allows the local Cartesian coordinates to differ. It requires the restrictions to read the same entries of one completed table and the same orientation bits. In particular, pairwise agreement of projections of the original ring relations is insufficient.

## 1. Exact statement

Use labels $I$, a finite list $C$ of requests, a real table $D_{ij}$ of squared distances and Boolean values $b_{abcd}$. Write

$$
V_p(a,b,c,d)=\det(p_b-p_a,p_c-p_a,p_d-p_a).
$$

The bit for an ordered quadruple is true exactly when its determinant is positive. A zero volume, including a repeated label, has bit false. The distances fix whether the volume vanishes, so a negative volume and a zero volume remain distinguishable.

**Theorem** ([prescribed_iff](../../../../TetraStereo/Combinatorics/UniversalAtlasPrescribed.lean)). The following statements are equivalent.

1. There is an injective placement $p:I\to\mathbb R^3$ with squared distances $D$, satisfying all requests in $C$ and realizing exactly the specified $b$.
2. For every set of at most five labels there is an injective placement of those labels with their entries of $D$, satisfying all requests supported on the set and realizing all its entries of $b$.

No rank, symmetry, distinctness of distances or generic position is assumed of the submitted data. Local failure detects invalid inputs, including a nonzero diagonal. The Lean theorem allows arbitrary label types. The executable decision takes a finite indexing of the labels.

For a partial observation rule $P$, the quantifier order is

$$
\exists D\ \exists b\quad\bigl[P(D)\ \land
\forall S\ (|S|\le 5\ \Longrightarrow\ \exists p_S\ \text{fitting }(D,b,C)|_S)\bigr].
$$

The placement $p_S$ can depend on $S$. Neither the distances nor the bits may depend on it. [partial_five and compile_five](../../../../TetraStereo/Combinatorics/UniversalAtlasFive.lean) connect the completion formulation to Cartesian existence and the finite formula compiler. For the compiled request list on a finite nonempty domain, [packet_five](../../../../TetraStereo/Combinatorics/UniversalAtlasPrescribed.lean) replaces the full real table variable by at most four labelled rows, with every submitted row checked against its reconstruction.

### What is meant by chemical input

The [request language](../../../../TetraStereo/Combinatorics/UniversalStereo.lean) includes bond and nonbond length intervals, dot products, cosine intervals for bends, ordered determinant hands, planar E/Z with the two selected ligands supplied, and disjointness of two specified closed segments. Length intervals apply to lengths. The optional table observations apply to squared lengths. Bends need nonzero vectors. The alkene predicate requires nonzero parallel or antiparallel plane normals.

All atom labels must have distinct positions. Only the stated contacts and disjointness conditions are required. This model supplies no implicit valence, planarity at other sites, ligand ranking, ring strain, energy, kinetic barrier or experimental stability criteria. A positive decision certifies existence under the supplied geometry. A negative one excludes that model. Neither conclusion by itself settles isolation, synthesis or an IUPAC name.

## 2. Why five labels suffice

**Recover the metric.** Choose a noncollinear triangle $ABC$ if one exists. For each $i$, align a witness for $ABCi$ with that same triangle by a proper motion. Three points can always be aligned without a reflection of the ambient frame. The three distances determine the projected position and the magnitude of the height. The bit for $ABCi$ determines its side whenever the height is nonzero.

There is an exact identity behind the construction. Let $p,q$ agree in all three anchor rows, let $\Delta$ be the squared area of the parallelogram on $AB,AC$, and write $V_i=V_p(A,B,C,i)$, $V'_i=V_q(A,B,C,i)$. Then

$$
2(V_i V_j-V'_i V'_j)=\Delta\,(D^q_{ij}-D^p_{ij}).
$$

The diagonal gives $V_i^2=(V'_i)^2$. The shared bits give equality of the products. In the witness on $ABCij$ the anchor data and both signs agree with the assembled placement, so $D_{ij}$ agrees too. This works when either height vanishes. If there is no noncollinear triangle, four-label restrictions force a rank-one Gram identity. Two distinct labels fix the scale and direction of a line. Empty and singleton cases need no direction. See [the identity](../../../../TetraStereo/Combinatorics/UniversalAtlasHeight.lean), [alignment](../../../../TetraStereo/Combinatorics/UniversalAtlasAlign.lean) and [the collinear case](../../../../TetraStereo/Combinatorics/UniversalAtlasLine.lean).

**Recover all signs.** The anchor construction alone does not yet verify the bits on arbitrary tetrahedra. Compare the assembled placement with a witness on any five labels. Equal distances permit just one orientation choice for all nonzero determinants on those labels. Any two nondegenerate tetrahedra can be connected by replacing one label at a time while keeping each intermediate volume nonzero, then reordering. To see why a step exists, expand the mixed determinant in a target label. A nonzero product forces a nonzero exchange term. Labels already installed can be retained. Each comparison uses at most five labels. Agreement or disagreement therefore propagates to every nonzero tetrahedron. One global inversion suffices if needed. Flat bits are forced directly. The other six predicates survive reflection. See [exchange](../../../../TetraStereo/Combinatorics/UniversalAtlasExchange.lean) and [orientation transport](../../../../TetraStereo/Combinatorics/UniversalAtlasSigns.lean).

### Three obstructions that separate the thresholds

* **Four with auxiliary signs.** Five labels with all off-diagonal squared distances 8 would form a regular four-simplex. Every four fit a regular tetrahedron. The quadruple bits can be chosen consistently on those four-label tests because intersections of distinct four-sets contain no nonflat tetrahedron. The full anchored Gram matrix has rank four. [FiveSharp.sharp](../../../../TetraStereo/Combinatorics/UniversalAtlasFiveSharp.lean) and [oriented_four_iff](../../../../TetraStereo/Combinatorics/UniversalAtlasFiveSharpFour.lean).
* **Five with distances alone.** Partition six labels into two triples. Use squared distance 12 within triples and 7 across. Every five form a triangular bipyramid with equatorial radius 2 and pole heights $\pm\sqrt3$. All six are impossible even in higher Euclidean dimension. The mean squared separation across the two triples must be at least $4+4=8$ by the centroid identity. In three dimensions the obstruction has another description. Relative to one triangle, the other three labels would have to be pairwise on opposite sides. Three shared signs expose that contradiction. [Six.sharp](../../../../TetraStereo/Combinatorics/UniversalAtlasSix.lean) and [the metric upper bound](../../../../TetraStereo/Combinatorics/UniversalAtlasMenger.lean).
* **Seven with requested hands alone.** Use the full table of $p_i=(i,i^2,i^3)$, $0\le i<8$. Request a positive hand on $0123$ and a negative hand on $4567$. Each reference determinant is 12. The table fixes their product at $144$. Every proper restriction sees at most one request and can choose its own reflection. [Sharp.sharp](../../../../TetraStereo/Combinatorics/UniversalAtlasSharp.lean) and [eight_iff](../../../../TetraStereo/Combinatorics/UniversalAtlasLocal.lean).

## 3. What the intersection pattern actually determines

Fix a complete table with a feasible reference assignment. Make one vertex for each requested hand. Join two when the union of their supports contains at most $k$ distinct labels. Let $c_k$ be the number of connected components, counting isolated vertices.

For $k\ge4$, two hands visible in one test must either both keep their reference signs or both reverse. Along a connected component the reversal bit is constant. Conversely, in each restriction all visible hands lie in one component. The restriction can use the reference pose or its inversion according to that component. Thus

$$
N_{\mathrm{local}}(k)=2^{c_k},\qquad
N_{\mathrm{global}}=2\quad\text{if any hand is present.}
$$

With no hands both counts are one. The count concerns assignments with the table fixed. [sign_criterion](../../../../TetraStereo/Combinatorics/UniversalAtlasSplit.lean) proves the connectivity criterion. [count_local and count_global](../../../../TetraStereo/Combinatorics/UniversalAtlasSplitCount.lean) count assignments on labelled occurrences, including repeated requests.

One extra geometric tetrahedron can link any two nonzero tetrahedra at test size six. Insert two labels of the first into the second by exchange. The intermediate tetrahedron shares at least two labels with each. The [bridge theorem](../../../../TetraStereo/Combinatorics/UniversalAtlasExchangeBridge.lean) requires no new atom or general-position assumption. As a consequence, $c_6-1$ such probes suffice when $c_6>0$, by joining one representative of each component to a fixed one. This is an upper bound. A single probe can sometimes meet more than two components.

### A branch visible only with the right orientation data

The [audit](../../../../tools/ring_atlas_audit.py) reads nine saved integer-coordinate inputs. At each selected center it orders the center first, followed by the three lowest-index neighbors. Every selected determinant was nonzero. These are labelled geometric signs. The ordering carries no CIP interpretation.

| Input | Atoms | Selected hands | Components for $k=4,5,6,7,8$ | Unordered pairs read / verified |
| --- | ---: | ---: | --- | ---: |
| Linear 12-mer, all atoms, two inputs | 255 | 60 | 60, 60, 12, 1, 1 | 1,010 / 32,385 |
| Linear 12-mer, heavy atoms, two inputs | 133 | 60 | 60, 60, 12, 1, 1 | 522 / 8,778 |
| Branched 12-mer, all atoms, two inputs | 255 | 60 | 60, 60, 12, 2, 1 | 1,010 / 32,385 |
| Branched 12-mer, heavy atoms, two inputs | 133 | 60 | 60, 60, 12, 2, 1 | 522 / 8,778 |
| β-Cyclodextrin host | 77 | 35 | 35, 35, 7, 1, 1 | 298 / 2,926 |

Both 12-mers allow 4,096 local assignments at six labels. At seven labels, the linear structure allows two and the branched structure allows four. In the branched case the 60 centers split 40 to 20. Even joining centers whenever their full closed neighborhoods share at least one label leaves that split. This gives an upper bound on the edges available for any choice of three neighbors per center. The shortest connection between the blocks runs along the three bonds $34\! -\!33\! -\!95\! -\!93$, with indices starting at zero. The residue graph places the extra branch through a C6 linkage.

In each all-atom branched input, **exactly three of 48** nonflat neighbor triples at additional centers connect the two blocks by themselves at seven labels. Their ordered quadruples are $(33,34,95,164)$, $(33,34,95,165)$ and $(33,95,164,165)$. Each uses one or both hydrogens at site 33. Adding any one of the three as an auxiliary orientation reduces the projected count from four to two. The heavy-atom version has no such additional bonded triple. A methylene group with labelled hydrogens can transmit a spatial orientation even though this calculation assigns no new chemical stereocenter there.

At six labels a pair of quadruples must share at least two labels. Even joining all eligible centers, including extra centers, whenever their full closed neighborhoods share two or more labels leaves twelve groups containing requests in each 12-mer. Eleven unrestricted geometric probes suffice to connect them. The archive lists the probes and their determinants. In this calculation inserting a probe means sharing a sign variable across tests. It does not require measuring a new stereochemical descriptor.

**Provenance and limits.** The eight 12-mer files are synthetic glucan models from the earlier all-views supplement, two coordinate sets per topology with and without explicit hydrogens. The counts above are per input. For β-cyclodextrin the input contains the connected host at major positions from [Seidel and Koleva, β-Cyclodextrin 10.41-hydrate, 2009](https://doi.org/10.1107/S160053680904865X), [data block I](https://pmc.ncbi.nlm.nih.gov/articles/PMC2971837/). The 35 sites there were selected by degree at least three. Those integer triples are scaled fractional coordinates. We use their ordinary coordinate-space distances solely to test reconstruction. They are not physical crystal distances in ångströms. The Python computation checks exact arithmetic on the stored integers, including all selected volume products against mixed determinants. It is separate from the Lean proof. No counts here measure conformer populations or unlabelled stereoisomers.

## 4. How many rows carry the geometry?

Pick any origin label $o$. Its distance row gives the diagonal of the anchored Gram matrix, and a row of distances gives a row of inner products via

$$
G_{ij}=(D_{oi}+D_{oj}-D_{ij})/2 .
$$

Find the first positive diagonal $G_{aa}$ in label order. Subtract the rank-one matrix with entries $G_{ai}G_{aj}/G_{aa}$. Iterate on the residual at most three times. For a genuine table each pivot removes a spatial dimension. Summing the extracted matrices and converting back to squared distances recovers the table. Lower rank stops early. For an arbitrary submitted array, the reconstruction has a three-dimensional placement, possibly with coincident sites. The verifier separately checks injectivity and agreement with the input.

[Adaptive.strategy](../../../../TetraStereo/Combinatorics/UniversalAtlasTightPolicy.lean) chooses each row using only previously read rows. With four distinct selected labels, symmetry and the zero diagonal leave $4n-10$ distinct unordered pairs to read. Every audit input selected rows 0 through 3. The independent audit compared the reconstructed values to every coordinate-derived pair, including those never queried by the reader.

**Three adaptive rows cannot always suffice.** On five rational moment-curve points, run any deterministic three-row strategy. Extend its queried labels to three distinct anchors if needed. Reflect one of the two remaining points across their plane. All answers stay fixed. The squared distance between the two remaining points changes by $4 f(x) f(y)/\lVert N\rVert^2$, with $N$ the plane normal normalized to have last coordinate one and $f(t)=(t-a)(t-b)(t-c)$. Both factors are nonzero. The reflected data are rational and injective. This refutes the strategy on one of the two tables. The [lower bound](../../../../TetraStereo/Combinatorics/UniversalAtlasTightRows.lean) concerns whole-row queries and exact table recovery.

**The ambiguity can be exponential.** Three noncollinear anchor rows fix absolute heights. Take one off-plane point as reference. If $k$ other points are off-plane, their relative signs determine the entire completed table. There are at most $2^k$ tables, and just one in the wholly planar case for realizable data. Equality is possible for every $k$. Take the origin, the first two unit vectors, the third unit vector as reference, and points $(i+2,0,\pm1)$ for $0\le i<k$. Each sign can vary independently. Distances to the reference distinguish all resulting tables. See [the bound](../../../../TetraStereo/Combinatorics/UniversalAtlasHeightCount.lean) and [the sharp family](../../../../TetraStereo/Combinatorics/UniversalAtlasHeightSharp.lean).

## 5. A decision procedure with a verified fast path

[solveM](../../../../TetraStereo/Combinatorics/UniversalAtlasSolve.lean) takes any finite list of requests and optional rational squared distances. The solver returns a Boolean. [solveM_five](../../../../TetraStereo/Combinatorics/UniversalAtlasSolve.lean) equates acceptance with existence of a common real completion passing the five-label criterion. The implementation can avoid enumerating quadruples and five-sets.

1. Preserve every explicit directed reading. Fill only missing entries by a zero diagonal or a reverse reading if available. A conflict between directions remains a conflict.
2. Try a reconstruction with zeros in the remaining holes. Accept if the reconstructed table is injective, matches all readings and passes all predicates in one common orientation.
3. After a failed trial, reject if the base and every chosen pivot row were fully observed after normalization. In that case [available_forces](../../../../TetraStereo/Combinatorics/UniversalAtlasAvailable.lean) proves that **every real metric completion** would have equalled this reconstruction. If the rows are unavailable, uniqueness is undecided.
4. Otherwise compile each observed squared distance as an exact inner product of a displacement with itself. Invoke [real elimination](../../../../TetraStereo/Combinatorics/UniversalAtlasFallback.lean) on the resulting common placement problem. The empty label set goes directly to this decision.

[solveM_sparse](../../../../TetraStereo/Combinatorics/UniversalAtlasSparse.lean) covers any rational source table, even malformed. If its four adaptively selected rows occur exactly in the normalized observations, the fast path suffices. For a valid source table whose other readings also agree, [sparse_dense](../../../../TetraStereo/Combinatorics/UniversalAtlasSparse.lean) gives identical answers to the dense decision for every request list. An extra contradictory reading can of course change the decision.

**Why the predicate check is linear in the request count.** Fix the first requested hand as reference. For its three displacement columns $X$ and those of another hand $Y$, the mixed Gram determinant satisfies $\det(X^{\mathsf T}Y)=\det X\,\det Y$. All entries come from squared distances. The reference self-test rejects zero volume. Comparing each hand to the reference enforces one orientation for the entire list. The remaining predicates are reflection-invariant. The bend comparison uses the monotone map $x\mapsto x|x|$. For segment intersection the residual lies in the span of the two directions and offset, so testing its three inner products works even for dependent vectors. See [wordM](../../../../TetraStereo/Combinatorics/UniversalAtlasWord.lean), [band comparisons](../../../../TetraStereo/Combinatorics/UniversalAtlasCheckBand.lean) and [segment reduction](../../../../TetraStereo/Combinatorics/UniversalAtlasSegment.lean).

### Cost model

Let $n>0$ be the number of labels and $m$ the number of original requests. The [eager arithmetic RAM](../../../../TetraStereo/Combinatorics/HexagonRuntimeMeter.lean) has direct indexing and exact rational words. A fixed-size predicate or observation lookup counts as a template operation. A traversal charges even the suffix after an early match. The decision branches charge the selected path.

| Procedure | Upper bound in this model |
| --- | ---: |
| Predicate list on a prepared table | $4m+3$ |
| Dense rational table | $1710n^2+198n+4m+22$ |
| Proposed rational packet of at most four rows | $1710n^2+206n+4m+32$ |
| Public decision when the trial succeeds or the required rows are present | $1710n^2+213n+4m+44$ |

The fast bound includes materializing a square table. The linear query count concerns access to distinct input distances. [The segment refinement](../../../../TetraStereo/Combinatorics/UniversalAtlasSegmentMeter.lean) expands one prepared segment test to 2,043 steps in a finer arithmetic accounting. The table above counts it as a single local template.

For other nonempty inputs add $4n^2+3n+m+6$ and the cost of the general stereochemical solver on the expanded request list. [solveM_steps](../../../../TetraStereo/Combinatorics/UniversalAtlasSolve.lean) also covers zero labels. The [elimination recurrence](../../../../TetraStereo/Combinatorics/UniversalMeterDecide.lean) includes the row expansions, pivot work and evaluation of the projected formula. Its size depends on the instance. No polynomial bound for general completion is claimed. The meter excludes rational bit growth, parsing, compiler costs, memory management and elapsed time.

### Three tests that separate the cases

* **Two tetrahedra.** Take $A=0,B=e_1,C=e_2,X=(1,1,2),Y=(2,0,\pm3)$. The first three rows cannot choose the side of $Y$. With $u=XY^2$, equal requested hands force $u=3$ and opposite hands force $u=27$. The [public solver theorem](../../../../TetraStereo/Combinatorics/UniversalAtlasEndToEnd.lean) proves the equivalence for every rational $u$ with the first four rows supplied, including the rejection of 15 even without hand requests. On five sites those rows already contain every unordered pair.
* **A genuinely hidden pair.** For $0,e_1,e_2,e_3,(1,1,1),(2,2,2)$ supply only the first four rows. Both directions of the last pair are absent. The [six-site replay](../../../../TetraStereo/Combinatorics/UniversalAtlasMissing.lean) checks the selected labels, recovered squared distance 3, acceptance of 3, rejection of 4 and both cost bounds. The absence of the readings is a kernel theorem. The concrete computations are executable guards.
* **Rational data with only irrational completions.** For $0,e_1,e_2,e_3,(0,0,\pm\sqrt2)$ supply only the first three rows. They are rational. The two possible remaining squared distances are exactly $3-2\sqrt2$ and $3+2\sqrt2$. [values_iff and no_packet](../../../../TetraStereo/Combinatorics/UniversalAtlasIrrational.lean) prove that both occur and no rational packet can pass. [real_branch and acceptance](../../../../TetraStereo/Combinatorics/UniversalAtlasReal.lean) prove that the solver takes the real branch and accepts. This follows from the correctness theorem without a large elimination run. In particular, limiting a search to rational squared-distance completions would lose feasible structures.

## 6. Relation to earlier work and verification

The six-label metric bound is the three-dimensional case of [Menger's congruence-order theorem](https://onlinelibrary.wiley.com/doi/10.1111/itor.12170). [Sippl and Scheraga, *Cayley-Menger coordinates*, 1986](https://pmc.ncbi.nlm.nih.gov/articles/PMC323280/) characterize points by distances to a reference simplex. Here the references are selected adaptively and the lower bound allows arbitrary deterministic choices of the next row. [Timothy Havel, *Distance Geometry: Theory, Algorithms, and Chemical Applications*, p. 5, equations 36–38](https://web.mit.edu/tfhavel/www/Public/dg-review.pdf#page=5) describes the signed-volume product identity and the six-point exception to relying on five-point metric tests. [Porta, Rull and Thomas, *Sensor Localization from Distance and Orientation Constraints*, 2016](https://pmc.ncbi.nlm.nih.gov/articles/PMC4969840/) use relative orientations across common facets to reduce distance bounds. The present result specifies a different acceptance test. A single assignment of positivity bits to **all ordered quadruples**, together with one completed metric, makes five-site realizability necessary and sufficient, including degeneracies. The examples establish sharpness for the indicated information. Historical priority remains open.

The [focused entry point](../../../../TetraStereo/Combinatorics/UniversalAtlasResults.lean) checks 93 named results for unauthorized axiom dependencies. The proofs are separate from the 25 executable guards in the fixture, replay and missing-pair files, and from the nine Python audits. The reproduction archive contains the selected Lean sources, verification plan, incremental run log, tool, saved coordinates, input hashes and full audit output. The incremental build used the existing local dependency checkouts and cache.

The geometric theorem imposes no limit on the ring intersection pattern. Moving from that statement to universal chemical realizability still requires evidence that the chosen requests capture the physical question for each class of chemistry. In particular, the theorem does not infer priorities from a molecular graph, supply missing experimental tolerances or prove that a feasible embedding occupies a stable energy minimum.
