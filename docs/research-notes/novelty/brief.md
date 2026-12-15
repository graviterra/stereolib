# The mathematics of Stereolib in context

**The strongest lead is the empty-simplex theorem.** There is an exact published question, a short argument that goes both ways, and a clear distinction between an existing estimate and the proposed contribution. The next targets are the graph classification for joint closure, the sharp rank gap and the six-vertex motion theorem.

**Research review · December 14, 2026.** This is a first comparison of **277 catalogue entries across 23 subjects**, including examples, applications and open questions. Several entries depend on the same idea. Counting them as 277 discoveries would overstate the evidence. Each comparison concerns the referenced hypotheses. The underlying [project snapshot](https://github.com/graviterra/stereolib/tree/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes) is fixed. The [subject reports](reviews/README.md), [spreadsheet](review.csv) and [citation index](citations.csv) give the comparison and next test for each entry.

## 1. A proposed answer to a published question

### U03 · How complicated can an empty lattice simplex be?

An empty lattice simplex has integer vertices and contains no other integer point, including on its boundary. Its edge vectors generate a sublattice. Let c(d) be the largest possible minimum number of generators of the quotient group in dimension d. [Abend and Schymura, Question 5.2](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=16) ask whether the shortfall d − c(d) has logarithmic order. Their Remark 5.4 already points to zero sums in a particular dimension.

[The project’s Theorem 3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf#page=3) gives a proposed exact answer in terms of a different extremal problem. For a prime p, let wₚ(r) be the largest size of a subset of the r-dimensional vector space over the p-element field in which every zero sum of p terms consists of p copies of a single point. Repetitions are allowed.

**The deficit d − c(d) is the smallest r such that wₚ(r) ≥ d + 1 for some prime p.** In particular,

    ⌈log₄(d + 1)⌉ ≤ d − c(d) ≤ ⌈log₂(d + 1)⌉.

The key point is why both directions work.

1. **From a simplex to a set.** Translate one vertex to zero. In the Smith form of the edge matrix take a prime dividing the first nonunit invariant factor. It divides each subsequent one. If all factors are units take any prime. The rank modulo p is the dimension minus the number of nonunit factors. The vertex residues are distinct and admit only constant zero sums of length p. Otherwise their average would be an extra integer point in the simplex. Equal residues at two different vertices also give such an average, using one vertex once and the other p − 1 times.
2. **From a set to a simplex.** For a fixed p choose the least r and take d + 1 points. They span affinely by minimality. Normalize a field affine basis to zero and the r unit vectors. Lift each remaining point to integer coordinates and give it height p in its own new coordinate. A lattice point in the simplex must have barycentric coefficients in multiples of 1/p, first by the new heights, then by the basis coordinates and the sum-to-one condition. It is an average of p vertices. The zero-sum condition makes it a vertex. The extra coordinates give exactly d − r independent factors of order p.

The necessary bound on wₚ was available before this work. [Naslund, Theorem 2](https://arxiv.org/pdf/1701.04942#page=3) gives the prime-uniform estimate used here for odd primes. [Zakharov, Proposition 1.3](https://arxiv.org/pdf/2002.09892#page=3) gives a sharper estimate. For p = 2 the entire binary cube works. The potential contribution is the two-way identity and resulting answer to the question. The unconditional set estimate suffices. The stronger sequence conjecture is unnecessary.

**Priority test.** The [forward citation record](https://openalex.org/W4412450141) consulted during the audit returned one indexed citing work, on [graphical Hermite matrices](https://arxiv.org/abs/2511.03822). This is sparse evidence. Check theses, the authors’ subsequent work, terminal quotient singularities, finite-group codes of simplices and translations of the weak Erdős–Ginzburg–Ziv problem. Obtain independent expert review before making a priority claim. Keep [U07–U08](reviews/U.md#u07), the proposed exclusion of rank six in dimension nine, separate. Their finite and large-prime exclusions require substantially more verification.

## 2. The next comparisons, in order

| Entry | What could be new | Closest work and deciding test |
|---|---|---|
| [O05](reviews/O.md#o05) | When every ring can close separately, exactly which graphs always admit one simultaneous choice? | [Speyer’s Theorem 1](https://arxiv.org/pdf/math/0511233#page=1) and [Gurvich’s work](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/2005/2005-08.html) supply cycle gluing. Audit necessity, especially the transition from two allowed positive sizes to three and the primitive-dependence criterion. |
| [K03](reviews/K.md#k03) | The maximum real–binary rank gap ⌊(2h − 3)/5⌋ for the specified family at powers of two h ≥ 4 | [Egawa’s Theorem 2](https://doi.org/10.3836/tjm/1270042110) supplies the zero-sum partitions. Verify the bound on admissible component unions and the common decoder. A binary complement need not arise from a second real sign system. |
| [T02](reviews/T.md#t02) | Whether the combined invariants suffice for straight-edge motion of every labelled simple graph on six vertices | [Shinjo and Taniyama](https://doi.org/10.1016/S0166-8641(03)00101-9) and [Calvo](https://arxiv.org/pdf/math/9904037) supply ingredients. The 156 × 3,120 replay covers the finite classification. Check cell connectivity and all legal wall crossings separately. |
| [W03 and W05](reviews/W.md#w03) | For each k and inclusive clearance 0 ≤ r ≤ 1, there is an impossible word on a sufficiently long strip whose restriction to every k sites extends on the same strip. At L ≥ 5 and 1 < r ≤ √(8/3), exactly eight words survive. | [Gottlob, Proposition 4.2](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf#page=14) supplies the logic of projections. Check the geometric repairs on one fixed graph, the endpoint inequalities and work on constrained walks. |
| [D01–D02](reviews/D.md#d01) | A sharp lower bound on the number of distinct four-point sums under independence modulo affine functions | [Abbondati, Calderini and Villa](https://arxiv.org/pdf/2302.13922#page=5) study when all values occur. Search for the minimum in coding theory using the formulation below. |
| [V05](reviews/V.md#v05) | One generic placement, every registered view, an exact connectivity threshold and dimension of bad axes | [Line rigidity](https://link.springer.com/article/10.1007/s00493-024-00119-x) and [phase retrieval](https://math.umd.edu/~rvbalan/PAPERS/MyPapers/AbsValFrame_ACHAarticle.pdf) provide the starting point. Check subspace-restricted inputs with unrestricted competing lifts. |
| [J03](reviews/J.md#j03) | Every proper connected subtree can pass while the full system fails at arbitrary denominator depth | The marked class itself is a [Bockstein](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312). Search for the simultaneous sign realization with fixed readings, hidden arms and exact sign closure. |
| [F07](reviews/F.md#f07) | A shortest six-row representative for each individual nonzero class killed by two at excess three under full pairing | Check the rank-seven search and full-rank exclusion. Existence of a nonzero class under these hypotheses is open. This distinction affects how to state the theorem. |

## 3. What to credit immediately

- [K10](reviews/K.md#k10) follows by applying [Li, Shi and Ling, Theorem 3.4](https://arxiv.org/pdf/2312.09482#page=6) to the row code of labels and a code generated by disjoint pair indicators. This includes the exact boundary with repeated labels.
- [F02](reviews/F.md#f02) follows from the [near-factorization exclusion of de Caen and coauthors, Example 7](https://link.springer.com/article/10.1007/s10801-026-01542-7). For nonempty factors, two nonsingleton factors would already give a forbidden two-set factorization after grouping the other factors.
- [P01](reviews/P.md#p01) has a direct linear precedent including specified zeros in [Karp and Williams, Lemma 3.7(ii)](https://arxiv.org/pdf/1608.08288#page=11). The remaining target is the geometric lifting argument preserving prescribed lengths and zero bends.
- [S12](reviews/S.md#s12) follows from the [Linial–Radhakrishnan bound](https://arxiv.org/pdf/2310.13277#page=2). The [S16](reviews/S.md#s16) degree estimate follows using [Carlet’s graph indicator formula](https://opencryptology.org/2020/372). The infinite construction attaining the estimate needs its own comparison.
- [M01](reviews/M.md#m01) matches [Jan Simon’s thesis, Example 3.15, pair P.4](https://publications.rwth-aachen.de/record/698365/files/698365.pdf?subformat=pdfa#page=108). With zero-based indexing modulo 24 the first printed string maps to recording 2 by i ↦ 7 − i, and the second to recording 1 by i ↦ i + 20. Check prior use of the particular four-position stencils and the molecular transfer. [M07](reviews/M.md#m07) uses the [classical Birkhoff circuit](https://link.springer.com/content/pdf/10.1007/s10801-009-0173-4.pdf#page=3).

## 4. A second way to search for D01

Let H be the binary code with one check column (1,x) for every m-bit x, with m ≥ 2. For m ≥ 3 this is the extended Hamming code. The same description includes the length-four repetition code. Its words of minimum weight four are the four-element sets with XOR zero, precisely affine planes. This is the language of [vanishing flats](https://arxiv.org/pdf/2006.01941#page=3).

Every linear map H → 𝔽₂ᵏ extends linearly to the ambient coordinate space by extending a basis. Its columns there assign a vector F(x) to each position x. The map on H is onto precisely when no nonzero output combination is affine on x, since the dual code consists of the affine functions. Thus zero together with the images of the minimum-weight words is exactly the set of four-point sums of F. A repeated point in a zero-XOR quadruple forces pairwise cancellation. The zero value has to be included even if no minimum-weight word maps to it.

This translates D01 into a minimum number of occupied syndromes. The proposed lower bound is 1 + k + k(k − 1)/2. One attractive proof shortcut fails. On four input bits take the six quadratic monomials in distinct pairs. Their four-point sums are the six two-row minors of the direction vectors, so they satisfy the quadratic relation p₁₂p₃₄ + p₁₃p₂₄ + p₁₄p₂₃ = 0. The [check](checks/verify.py) finds 36 values including zero. Quadratic evaluation on the image can have a kernel even when the cardinality bound holds. A proof relying on injectivity of that evaluation would therefore need a different argument.

## 5. Proposed refinements from the review

These are **draft arguments**. Their mathematical correctness and historical priority require outside review.

- [J15 sparse construction and proof](working-notes/sparse.md) and [general graph minimum](working-notes/graph.md). For k = 2ᵖ ≥ 16 the least odd integer at least 4k/3 pair tests suffices and is necessary under the stated graph restrictions. At 64 rows the specified encoding drops from 2,034 arms to 102. The edge tests must suffice without assistance from the observed columns. The general graph argument treats every even size. This is a hidden-arm example.
- [N16 weighted inequality](reviews/N.md#n16). For real weights with distinct subset sums and a nonzero target, weight each signed representation by z to the number of terms used. For 0 < z ≤ 1/2 the total is at most z + ⋯ + zⁿ. Equality forces scaled powers of two in absolute value. The argument uses disjoint starting subsets and a recursion. A replay checked 19,915 exact cases. The next comparison is with sharp coefficients of [Riesz products](https://arxiv.org/pdf/math/0605520#page=9).
- [W03 and W08 geometry arguments](working-notes/geometry.md). A proposed shorter strip needs 272 rail steps at k = 20 in place of the published note’s construction with 2,904. An independent rerun of the proposed construction checked 84 repairs at that k across four tail lengths. A separate extension computes the stress constant on subdivided complete graphs. Higher valence is a mathematical extension.

## 6. Qualifications for reading the catalogue

**S21.** The snapshot cites 2,254 sites at excess three. [Theorem 7 of the paired study](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf) gives 145 under its unique direct realization hypotheses. Use that stronger bound with its exact conditions.

**T03.** The [English](https://www.mathnet.ru/eng/rm9227) and [Russian](https://www.mathnet.ru/rus/rm9227) journal versions both print 30. The project’s [independent certificate](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/six-vertex-28-certificate.md) yields 28 in the stated model. A [transcription of Glushak’s 2008 dissertation abstract](https://fizmathim.com/lineynye-vlozheniya-grafov-v-trehmernoe-evklidovo-prostranstvo) also shows 28 beside (12,3). Verify the original figures and indexing before claiming the discrepancy was first corrected here.

**P04.** The positive six-ring witnesses at 212–216 pm use the flexible branch at p = 40/27. The chairs at p = 2 enter the exclusion argument. Keep those geometries distinct in descriptions of [the result](reviews/P.md#p04).

**V05.** The exceptional-axis formula d − κ assumes a connected, noncomplete measurement graph with 1 ≤ κ ≤ d. A disconnected graph would give κ = 0 and the formula would exceed the dimension of the space of axes. See [the graph comparison](reviews/V.md#v05).

**F02.** All factors must be nonempty. If an empty factor were allowed, its product with two two-element sets would admit an empty bijection onto the punctured zero space. The [formal proof](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactPuncturedProduct.lean#L132-L155) includes the hypothesis.

**C02 and C12.** Both ring constructions start at two sites. With a single site, equating its signs already omits exactly one reading.

## How to use this review

The spreadsheet preserves the previous values, marks six earlier fields with “Snapshot” and adds the first comparison, the source, the overlap, the unresolved test and the full discussion. A candidate means there is a specific difference worth testing against more literature. A prior implication can coexist with a useful independent proof, Lean formalization or chemical application. Some sources give general background. Others state the precise theorem used. A comparison alone never establishes originality. Several source leads were checked at the abstract or theorem-statement level. The entry text distinguishes the available support where it affects a conclusion.

AI assistants prepared this first comparison for Stereolib. GPT research agents reviewed separate subjects and other agents challenged the arguments. First-person statements refer to checks made during this review. Grok assisted with the zero-sum, four-point and Boolean-degree arguments. Its direct literature retrieval was restricted, so it served as a mathematical cross-check. Citations come from the literature searches and project sources. The [replay instructions](checks/README.md) distinguish new finite checks from prior kernel evidence. No Lean builds were launched. The review leaves universal chemical completeness open. External publication links can require institutional access.
