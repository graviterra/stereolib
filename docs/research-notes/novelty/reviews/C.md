# C · What one closed projection can encode

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## C01

### Prescribing every word and its multiplicity

**Catalogue claim**

For any list of nonnegative counts on p-bit words, one ideal projected perimeter realizes twice each count, paired by depth reversal, with additional output sites fixed to Z. All-zero counts mean inconsistency.

Evidence in snapshot · Written argument

[lift-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/lift-note.pdf) · [projected-alkene-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/projected-alkene-note.pdf)

**Assessment** Candidate geometric realization.

[Liberti et al., Theorem 3.3](https://arxiv.org/pdf/2006.11523#page=4) and [counting subset sum, p. 62 of the PDF](https://reflexion.hec.ca/docs/theses/002650.PDF#page=62)

Cycle displacement equations and reductions preserving counts are established. A one-hot selector can already encode an arbitrary finite list algebraically, with one choice per copy of a word. The contribution in the perimeter note is to realize those choices by lifts of one fixed-length, fixed-angle orthographic drawing, with all surplus readings fixed to Z, the factor two from reversal explicit and no unintended lifts.

**Next test**

Check previous molecular distance geometry reductions for endpoint constraints, fixed padding and exact degeneracies together. Counts here are discrete and do not imply thermal weights.

## C02

### The first single forbidden word

**Domain.** The ring model has at least two sites.

**Catalogue claim**

Without extra sites, a single missing word is possible exactly from six sites onward. At five the largest proper support is 30. A 72-carbon example realizes 63 words in 206 reversal pairs.

Evidence in snapshot · Written argument + Finite evidence

[lift-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/lift-note.pdf)

**Assessment** Candidate sharp threshold.

[Groenland and Johnston, Theorems 1–2](https://arxiv.org/pdf/1810.02729#page=2) and [project Theorem 2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/lift-note.pdf)

The model starts with at least two sites. With a single site, equating its signs trivially excludes one word. A missing word in the image of pair products can have many underlying sign vectors. Bounds on intersection sizes count those vectors before projection. The six-site transition concerns supports without padding and arbitrary lift multiplicities. It does not follow by taking a cube with one missing corner.

**Next test**

Audit the five-site impossibility and the extension from six to every larger size. Compare with projections of exact threshold gates under disjoint pair XOR.

## C03

### Cost of universal closure

**Catalogue claim**

For N = 2ᵖ requested words the worst required number of sites grows between (1−o(1))√N and (2+o(1))√N. Separate bounds control the largest integer coefficient.

Evidence in snapshot · Written argument

[lift-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/lift-note.pdf)

**Assessment** Mixed result.

[Anthony et al., Theorem 1](https://personal.lse.ac.uk/anthony/Quadratization_web.pdf#page=9) and [Babai et al., exact threshold weights](https://homepage.mi-ras.ru/~podolskii/files/ExactWeights.pdf)

The square-root order in the number of truth-table entries also appears in quadratizations of arbitrary real-valued functions. That model minimizes a quadratic expression over extra bits, whereas this model asks about zeros of a signed equation with paired readings. A basis of the zero corners already gives the lower order by counting. The (2+o(1)) upper construction with exactly one reversal pair per accepted word is the stronger comparison. Integer weights require their own comparison with exact-threshold functions.

**Next test**

Search existential linear equalities with unique Boolean witnesses and compare leading constants. Do not transfer a bound on unprojected weights without proving it survives projection.

## C04

### Pairwise constraints versus one perimeter

**Catalogue claim**

For an affine table, the least number of hidden switches per reading in the pairwise model is the generator basis load b(C). A two-edge parity description has the dual criterion b(C⊥) ≤ 4.

Evidence in snapshot · Written argument

[code-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/code-note.pdf)

**Assessment** Established tools with new identification to check.

[Gopalan et al., §2](https://arxiv.org/pdf/cs/0609072#page=3) and [Knauer, §1](https://arxiv.org/pdf/2609.02080)

Majority closure of a binary constraint relation and the basis number of a binary matroid are established. Among rows differing on a chosen switch take a closest pair. A majority with a separating row would shorten it unless all changed coordinates agree up to complementation throughout. The changes of the resulting groups span the report differences, giving the basis-load bound. Unconstrained switches achieve equality on affine tables. The dual two-edge criterion asks a different representation question.

**Next test**

Look for the same quotient argument for maps from bijunctive solution sets and compare how the parity reports are allowed to read variables.

## C05

### A linear separation of local and global models

**Catalogue claim**

Simplex words of rank r require arity r in the pairwise model yet admit one reversal pair per word on a single ring. A separate family has exponentially many words and linearly growing required arity.

Evidence in snapshot · Written argument + Finite evidence

[code-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/code-note.pdf)

**Assessment** Candidate model separation.

[Gallager, §§II–III](https://luca-giuzzi.unibs.it/Research/Coding/Files/Gallager.pdf) and [the project’s Theorems 3–4](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/code-note.pdf)

In the simplex code every change of basis permutes the nonzero columns. The all-ones column forces load r. Gallager’s ensembles supply the linear-distance phenomenon for the second family. The residual result combines these obstructions for arbitrary hidden pairwise constraints with one signed perimeter realizing the same table. Unique lifts are asserted for the simplex construction.

**Next test**

Compare with bounded occurrence and hidden-variable realizations of linear codes. Count what the reporter can inspect, separately from check size.

## C06

### When a single difference per site suffices

**Catalogue claim**

A linear table can be the support of one homogeneous equation on ternary differences exactly when its generator matroid is regular. Equivalently its systematic generator can be signed to a totally unimodular matrix.

Evidence in snapshot · Written argument + Finite evidence

[sparse-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sparse-note.pdf)

**Assessment** Partial overlap.

[Ghouila–Houri criterion, Theorem 8](https://www.cs.dartmouth.edu/~deepc/PUBS/CKP-full.pdf#page=17) and [Tutte’s criterion, Theorem 1.4.6 in this account](https://ir.cwi.nl/pub/21445/21445A.pdf#page=47)

Once the covering space has dimension k, choose lifts with unit pivot entries. Every subset of these rows admits signs giving a ternary sum. This is the classical criterion, and the signed systematic matrix identifies a regular matroid. The step to investigate is why an arbitrary-dimensional exact cover collapses to dimension k. For a ternary lift x and a signed pivot row a, lift their binary sum by b. The ternary half-sum (a+b−x)/2 has fewer pivots. Exactness permits induction.

**Next test**

Search regular chain groups and unimodular subspaces for this particular support-only hypothesis. Cite the signed-matrix equivalence separately.

## C07

### The cost of nonregularity

**Catalogue claim**

A difference-only cover of a nonregular code needs at least six false positives. The first optimum has length 11 and a unique target up to permutation. The seven-site simplex alone needs seven extras. Two signs remove them.

Evidence in snapshot · Written argument + Finite evidence

[sparse-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sparse-note.pdf)

**Assessment** Candidate sharp obstruction.

[Tutte’s regularity criterion](https://ir.cwi.nl/pub/21445/21445A.pdf#page=47) and [project Theorems 3–4](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sparse-note.pdf#page=7)

Excluded minors detect nonregularity. They do not by themselves specify the minimum number of extraneous support words. Repeated columns preserve nonregularity but can improve this minimum. The length-eleven criterion requires all seven rank-three labels and duplicates containing a simplex support. It concerns difference-only covers and allows other models to avoid the obstruction.

**Next test**

Audit the Fano and dual-Fano reductions and the duplicated-column equality case. Check earlier approximate chain-group representations.

## C08

### Sparse label sets still close directly

**Catalogue claim**

A difference-basis construction gives an equation on the original arms for affine tables with n at least a constant times (1+k)·2^(5k/11)/log₂(2+k), where k is rank. The argument includes a Sidon-set covering bound.

Evidence in snapshot · Written argument

[sparse-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sparse-note.pdf)

**Assessment** Candidate quantitative extension.

[Alon, Bukh and Sudakov, Theorem 1.4 and proof](https://web.math.princeton.edu/~nalon/PDFS/dkakeya2.pdf#page=3)

Their small-basis construction covers prescribed points by translates of a common set. The project explicitly adapts it. Its later Sidon-set argument, savings relative to disjoint block reservations and sign realization produce the 5/11 exponent with a logarithmic factor. The explicit 6/13 bound and the randomized endpoint should not be interchanged.

**Next test**

Compare lower-density Erdős–Newman results in elementary abelian groups with the precise number of available blocks. Covering a subset differs from obtaining equality with a full sumset.

## C09

### How much four-site information is necessary?

**Catalogue claim**

For binary labels including zero of density 1/2+ε, put m=floor(log₂(1/ε)). Beyond all triples, at most 2^(m−1)−m independent four-site checks suffice, sharply. The first two thresholds are 5/8 and 9/16.

Evidence in snapshot · Written argument

[span-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/span-note.pdf)

**Assessment** Candidate sharp range.

[Davydov–Tombak and Kneser, Theorems 1 and 4 as given by Lev](https://math.haifa.ac.il/seva/Papers/SFF5n.pdf#page=2)

The prior theorems control periodicity of large binary sum-free sets and size of sumsets. The parameter here is the dimension of functions obeying triangle relations modulo global linear functions. It equals the number of extra independent four-site checks needed. Compare the sharp bound and equality structure in the project’s Theorem 3 with the input periodicity theorem. Merely recognizing the first density threshold would leave the rest unresolved.

**Next test**

Search affine cap and binary matroid cycle spaces generated by triangles. Track whether the density boundary is strict.

## C10

### Completing by independent missing labels

**Catalogue claim**

Above half density, max(0,m−2) independent missing labels suffice to generate all checks by triples, sharply at each size. At half density a spanning set needs at most k−2, sharp for k ≥ 4. Temporary labels can be eliminated.

Evidence in snapshot · Written argument

[span-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/span-note.pdf)

**Assessment** Candidate completion theorem.

[Lev’s restatement of binary periodicity and Kneser](https://math.haifa.ac.il/seva/Papers/SFF5n.pdf#page=2) and [project Theorems 4–5](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/span-note.pdf)

C09 counts linear dependencies. C10 minimizes actual independent new labels that make all checks consequences of triples. One new label can remove several independent obstructions. The equality case at density one half assumes spanning. Converting a completion back to a system on the original sites imposes a second constraint.

**Next test**

Search minimum triangle completions of binary matroids with specified labels and constraints on the independence of inserted elements.

## C11

### Reusing sites to enforce many checks

**Catalogue claim**

Disjoint reservations leaving at most two endpoints per check permit direct closure under the stated odd-size condition. Any syndrome with d independent checks works once n ≥ C d log(2d).

Evidence in snapshot · Written argument

[span-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/span-note.pdf)

**Assessment** Candidate uniform realization.

[Franks and Saks, §1](https://arxiv.org/pdf/1807.04318) and [project Theorems 1 and 8](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/span-note.pdf)

Hall’s theorem accounts for a simple reservation subcase. The direct construction for disjoint reservations needs the extra free site when any reserved set has odd size. The large result prescribes arbitrary differences between two choices in each column and requires a single construction serving all words. Results for the discrepancy of a sampled matrix do not immediately give this simultaneous assertion.

**Next test**

Compare two-choice discrepancy and adversarial column selection, with repeated and zero columns included. Check the treatment of the additional even frequency.

## C12

### Perfect codes on one ring

**Domain.** The ring model has at least two sites.

**Catalogue claim**

Every affine binary perfect code and every translate of the extended binary Golay code has a realization on exactly its original sites. So do affine tables of rank or codimension at most six, including lengths through 13.

Evidence in snapshot · Written argument + Finite evidence

[flow-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/flow-note.pdf)

**Assessment** Candidate geometric realization.

[Knauer, §1 on basis number](https://arxiv.org/pdf/2609.02080) and [the project’s Theorems 1–2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/flow-note.pdf)

The ring model assumes at least two sites and the affine table must be nonempty. The Hamming and Golay families and their error-correcting properties are prior inputs. The theorem to assess is conversion into paired signed sums without any extra sites. The discrepancy result and prescribed orientation conditions are the essential steps. The conclusion controls support. It makes no uniqueness promise. Length at most thirteen is arithmetic once minimum of dimension and codimension at most six is established.

**Next test**

Compare flow representations of binary affine codes and sign-balancing of low-rank matrices, including the discrepancy equality cases.

## C13

### Extremal check congestion

**Catalogue claim**

Over all generator ranks five and six the respective worst minimum column loads of a parity-check basis are three and four. The note also isolates the exceptional sign-discrepancy cases.

Evidence in snapshot · Written argument + Finite evidence

[flow-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/flow-note.pdf)

**Assessment** Candidate finite extremum.

[Knauer, §1 and Theorem 1.2](https://arxiv.org/pdf/2609.02080#page=2) and [project Theorem 3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/flow-note.pdf#page=9)

The basis number is established. The extremal question fixes generator rank and minimizes the largest parity-check column load, allowing all binary matroids. Results restricted to graphic or regular matroids do not address the complete family. The rank-five certificate uses 1,326 sets closed under extension up to coordinates. It need not prove the sets pairwise inequivalent.

**Next test**

Check earlier small-rank binary matroid tables for basis congestion. Verify closure, the upper-bound bases and the lower witnesses separately.

## C14

### How complex must each hidden function be?

**Catalogue claim**

For random linear tables of fixed rate, total Walsh support of the lift functions has order n²/log n even with unrestricted extra sites. The note also gives degree and support bounds for particular constructions.

Evidence in snapshot · Written argument

[walsh-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/walsh-note.pdf)

**Assessment** Candidate asymptotic bound.

[Sanyal, Theorem 1.2](https://theoryofcomputing.org/articles/v015a011/v015a011.pdf#page=3) and [the project’s Theorems 1–3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/walsh-note.pdf)

The quantity M in Theorem 1 counts distinct frequencies in the union over all arm functions. It differs from summing their individual support sizes. Existing Fourier dimension bounds concern an individual Boolean function. The project’s lower argument gives a short description of the visible code from relations among the joint frequencies, uniformly over choices of witnesses and hidden sites. A generic count of circuits of a given size needs an additional reduction to apply here.

**Next test**

Use the phrase size of the union of Walsh supports. Compare with the complexity of realizing prescribed sets of XOR gates and Freiman models.

## C15

### Twelve frequencies instead of eleven

**Catalogue claim**

A rank-nine example uses twelve frequencies to cover 32 site labels and proves eleven insufficient. The 512 allowed coordinate models have unrestricted three-site readings.

Evidence in snapshot · Written argument + Finite evidence

[walsh-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/walsh-note.pdf)

**Assessment** Prior bound plus example.

[Mantel’s theorem, MIT 18.225](https://ocw.mit.edu/courses/18-225-graph-theory-and-additive-combinatorics-fall-2023/mit18_225_f23_lec02-05.pdf#page=2) and [the worked example, §11](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/walsh-note.pdf)

Draw one edge between representing frequencies per distinct nonzero label. A triangle would make three labels sum to zero. Thus any table with independent triples has at most floor(M²/4) distinct labels, already ruling out 11 for 32. The example even has all labels in one binary affine hyperplane, making the graph bipartite. The 12-frequency realization with two specific tetrad relations is the useful contribution.

**Next test**

Separate the elementary lower bound from the sign equations attaining it. Look for earlier optimal difference covers in affine hyperplanes.

## C16

### How long a list can always fit?

**Catalogue claim**

For fixed c < 3/11 with c positive and large n, any list of up to (1+c)n distinct words is the exact output of a real linear section of paired signs. There is also a rational subspace covering argument.

Evidence in snapshot · Written argument

[entropy-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/entropy-note.pdf)

**Assessment** Candidate uniform theorem.

[Odlyzko, random spans of sign vectors](https://doi.org/10.1016/0097-3165(88)90046-5) and [project Theorem 3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/entropy-note.pdf)

The old span question samples independent random cube vectors. Here each demanded word fixes the product within each sign pair of its own row. That creates dependencies and the list is adversarial. The guarantee for all sufficiently large lengths with any fixed c below 3/11 needs a uniform argument, including exclusion of accidental extra corners.

**Next test**

Check random matrices with prescribed pair products. Verify the borrowed minimizing-chain and lattice-count bounds under correlated sampling. Do not call 3/11 optimal.

## C17

### All possible surviving parity checks with free sites

**Catalogue claim**

For an arbitrary nonempty table, its attainable projected integer spans with a free extension are exactly the subspaces between the span of word differences and the space vanishing at fixed sites. The maximal choice controls all large subsets together.

Evidence in snapshot · Written argument

[full-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/full-note.pdf)

**Assessment** Candidate classification.

[Stanley, §2](https://arxiv.org/pdf/1602.00166#page=3) and [project Theorem 1](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/full-note.pdf#page=5)

Half-differences give the lower inclusion. A fixed report imposes a fixed signed equality on its arms, giving the upper inclusion. Primitive lattice duality explains the certificate. The candidate converse realizes every intermediate subspace with unique lifts up to reversal while every combination on new positions stays admissible. Fixed padding would solve a weaker problem.

**Next test**

Seek realization theorems for prescribed saturation of 0–1 sections with the same projection. Ask specifically whether all added positions remain free.

## C18

### Prescribing loss on the original coordinates

**Catalogue claim**

A direct realization can retain any intermediate parity space for affine tables with n ≥ C d log(2d). A separate block construction permits arbitrary combinations of lost checks when participating blocks have size at least eight.

Evidence in snapshot · Written argument

[direct-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/direct-note.pdf)

**Assessment** Candidate direct construction.

[Stanley, Theorems 2.1–2.4](https://arxiv.org/pdf/1602.00166#page=2) and [project Theorems 1–2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/direct-note.pdf)

Computing a saturation from a matrix is classical. Prescribing it while retaining exactly the original sites and the same reading table is a further inverse problem. The block result allows arbitrary mixtures of lost checks when each participating block has at least eight sites. The many-site syndrome result has a different hypothesis. Neither follows by simply deleting the free coordinates from C17.

**Next test**

Check whether the number eight is sharp for mixed checks, separately from one block. Compare with prescribed torsion and primitive representations.

## C19

### Same observations, radically different integer tests

**Catalogue claim**

Two eight-site sections give exactly the same 128 even words. Integer relaxation gives 128 versus 256. One drawing has multiple lifts. On another 32-site pair unique lifts coexist with 32 versus 8,192 parity words.

Evidence in snapshot · Written argument + Finite evidence

[direct-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/direct-note.pdf) · [entropy-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/entropy-note.pdf)

**Assessment** Checked examples in the project.

[Stanley, Theorem 2.3](https://arxiv.org/pdf/1602.00166#page=3) and [the 32-site case, Theorem 1](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/entropy-note.pdf)

Cokernel calculations are standard. The substantive information is which directions survive paired projection. The eight-site example has multiple lifts in the second table, independently confirmed in the D06 check. The 32-site table has only 32 words and unique lifts. The reported ratio of parity counts is 256, consistent with eight extra binary directions. This does not settle the single full even-class question S10.

**Next test**

Recompute both Smith bases and the projected action of each generator for the 32-site case. The count ratio alone does not identify the group.

## C20

### Asymptotically large loss survives local tests

**Catalogue claim**

At fixed positive rate, connected codes can have unique lifts and strikingly different projected integer spans. Further constructions give linear dual distance and an asymptotically full projection on every large subset under the stated bounds.

Evidence in snapshot · Written argument

[full-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/full-note.pdf) · [entropy-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/entropy-note.pdf)

**Assessment** Candidate asymptotic separation.

[Gallager, low-density codes](https://luca-giuzzi.unibs.it/Research/Coding/Files/Gallager.pdf) and [project Theorems 4–5](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/full-note.pdf)

Dual distance already determines which small subsets have full linear projections. The extra assertion concerns the projected, saturated integer span of every sufficiently large set of lifts. Theorem 4 gives uniqueness and a uniform bound. Theorem 5 adds linear dual distance but allows bounded multiplicity. Keeping one representative in the subset test does not prove uniqueness of the realization.

**Next test**

Compare robust saturation with generalized weights and list recovery. Avoid combining uniqueness and linear dual distance into one conclusion.

## C21

### One edit can flip a four-kind constraint

**Catalogue claim**

Changing three projected methylene positions interchanges the two parity classes of a tetrahedron, alkene, allene and cumulene. Every three-site table agrees. The note treats mixed alphabets and shared depth choices.

Evidence in snapshot · Written argument + Finite evidence

[mix-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mix-note.pdf)

**Assessment** Candidate geometric realization.

[O’Donnell, Proposition 6.31](https://arxiv.org/pdf/2105.10386#page=154) and [the mixed-site construction, §§1 and 7](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mix-note.pdf)

Each triple of a four-bit parity class occurs once because its final bit is forced. This basic marginal identity needs no priority claim. The work to compare is how a fixed constitution with several stereogenic site types and mirror constraints realizes both tables by moving only three projected methylenes. These are exact projected drawings.

**Next test**

Compare binary orthogonal trades and stereochemical reconstruction with the same fixed projected coordinates and allowed moves. Check free hydrogen and torsion conventions.
