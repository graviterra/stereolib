# S · Hidden signs and the first failure of a cycle

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## S01

### A cycle can be imitated starting at seven

**Catalogue claim**

One equation on 14 signs gives every even seven-bit reading exactly twice, with the two solutions related by a simultaneous flip. Every pair of slots can agree and disagree. The cycle classification through six makes seven minimal for at least three sites.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[columns-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/columns-note.pdf) · [unique-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unique-note.pdf) · [ContactSeven.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSeven.lean)

**Assessment** Candidate construction.

[Groenland and Johnston, Theorems 1, 2 and 9](https://arxiv.org/pdf/1810.02729#page=2)

The earlier question records how many corners lie in a linear section. After a sign switch and translation our problem also fixes a binary map on those corners. A cycle and two different hyperplanes all give 128 corners above the same 64 words. Counting alone cannot force this. The project’s extra requirement is one opposite pair over each even word, no odd word, and no proportional arm columns. We enumerated both hyperplanes from the weights, verified the fibers and excluded proportional columns. Minimality depends on S04.

**Next test**

Search exact threshold functions whose true set is a transversal of a prescribed binary subspace after pinning. Classify the two examples separately from the threshold.

## S02

### Six rows are necessary and sufficient

**Catalogue claim**

Six solutions distinguish all 14 columns up to sign. Five would omit two distinct four-bit columns whose XOR must vanish. The obstruction works for 2ᵈ−2 columns with even rows.

Evidence in snapshot · Written argument + Finite evidence

[columns-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/columns-note.pdf)

**Assessment** Prior implication plus example.

[Bajnok and Edwards, Theorem 3.2, p. 237](https://ajc.maths.uq.edu.au/pdf/68/ajc_v68_p229.pdf#page=9)

Normalize the columns by the first row and remove it. Distinct normalized columns from d+1 even rows give a zero-sum subset of the binary d-space. At size 2ᵈ−2, deleting zero if present leaves either 2ᵈ−2 or 2ᵈ−3 nonzero points. Both sizes are excluded by the theorem for d ≥ 2. Equivalently the two omitted vectors would have to be equal. The six actual rows for the particular 14-column section remain a useful certificate.

**Next test**

Credit the obstruction as elementary. Treat the realization in the prescribed section as a finite example.

## S03

### Composing the exception

**Catalogue claim**

The chain code has a two-sided inverse retaining a terminal sign. Dropping it identifies exactly global reversals. One terminal-bit difference factors as a product along the chain.

Evidence in snapshot · Lean component

[ContactSevenChain.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSevenChain.lean) · [columns-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/columns-note.pdf)

**Assessment** Established method with construction.

[Anashin, Khrennikov and Yurova, Theorem 2, p. 9](https://arxiv.org/pdf/1111.3093#page=9)

An identity bit plus an arbitrary function of previous bits is inverted successively. Order the five-bit blocks forward and the P variables backward, retaining the terminal bit. This accounts for inversion. Taking a Boolean difference through each one-bit affine step multiplies its coefficient. What needs the seven-site equation is that the required transfer functions actually arise from re-pairing physical signs and that only global reversal is lost.

**Next test**

Look for antipodal real sections realizing a triangular permutation by re-pairing alone. Use S16 for the stronger extremal claim.

## S04

### Classification through six

**Catalogue claim**

For paired readings of a real sign section with unique lifts up to reversal, only signed cycles occur at 3–6 sites. The six-site reduction has 928 orbits and 493,457 search states.

Evidence in snapshot · Written argument + Finite evidence

[unique-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unique-note.pdf)

**Assessment** Candidate classification.

[Melo and Winter, §3](https://arxiv.org/pdf/1712.01763) and [Groenland and Johnston, Theorem 9](https://arxiv.org/pdf/1810.02729)

The closest section results classify allowable counts in specified regimes. They do not classify pair maps up to signed permutations. We independently counted the orbits by averaging fixed spaces over all site permutations. Normalizing the off-diagonal matrix after each permutation gives a binary linear map. Summing 2 to the dimension of its fixed space and dividing by the group order gives 2, 6, 36 and 928 for 3–6 sites. This checks the starting reduction of the project’s Lemma 1, not all 493,457 six-site states.

**Next test**

Have an independent solver check the residual-line exclusions and terminal classes. Keep the computer-assisted qualification on S01 and S13.

## S05

### Quadratic rigidity through eight

**Catalogue claim**

After switching and pinning, quadratic arm bits force a cycle through eight sites. A quadratic exception needs at least nine sites and binary excess at least six. The seven-site example has a degree-six arm.

Evidence in snapshot · Written argument

[algebra-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/algebra-note.pdf) · [columns-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/columns-note.pdf)

**Assessment** Candidate rigidity theorem.

[Li et al., §II on vanishing flats](https://arxiv.org/pdf/2006.01941#page=3)

A vanishing four-point sum is an established way to detect the zero of a second derivative. Here the function is a section of the paired parity map and every corner in its real span must occur. That last property forces extra intersections of negative sets. The eight-site exclusion uses those intersections and a graph of vanishing triples. The usual four-point definition supplies no such graph constraint. The degree is computed after fixing an orientation in independent even-reading coordinates.

**Next test**

Check degree-two systematic encoders whose graph equals a real section. Verify the small case reduction independently before citing nine as a lower threshold.

## S06

### A bounded search for simple sign rules

**Catalogue claim**

A reduced quadratic exception with excess t has n ≤ 3t−3. A smallest one under a fixed cap has n ≤ 2t−2. An affine half of the arms forces excess at least four in a noncycle.

Evidence in snapshot · Written argument

[algebra-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/algebra-note.pdf) · [limit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/limit-note.pdf)

**Assessment** Candidate bounds.

[Li et al., §II](https://arxiv.org/pdf/2006.01941#page=3) and [Mirandola and Zémor, Theorem 3.3](https://arxiv.org/pdf/1501.06419#page=7)

The prior techniques control second differences and dimensions of products of codes. The project uses a maximal isotropic subspace of a specific alternating map, then matching and four-arm exclusions. The 3t−3 bound is for reduced quadratic exceptions. The stronger 2t−2 assumes minimality at a fixed cap. An affine half gives its own t ≥ 4 under different assumptions. These bounds should be cited separately.

**Next test**

Compare with bounded-rank spaces of alternating matrices and test whether any prior dimension bound preserves the allowed suppression operations.

## S07

### Local replacement by exact covers

**Catalogue claim**

At a cut, matching magnitudes need only cover compatible readings exactly once. The unique distinct-magnitude four-site block giving one parity class at one nonzero level admits two incompatible shortenings in a minimal exception.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[rigid-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/rigid-note.pdf) · [ContactReplacement.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactReplacement.lean)

**Assessment** Established method with candidate obstruction.

[Knuth, Algorithm X, pp. 2–3](https://arxiv.org/pdf/cs/0011047#page=3)

Matching each compatible reading exactly once is an exact-cover condition after the level sets are known. The claim specific to this model concerns the possible level sets of signed scalar sums. In the four-site case, distinct arm magnitudes, a nonzero level and parity restrict the signs, and the two shortenings are used against minimality. Generic exact-cover algorithms do not supply that classification.

**Next test**

Compare with families of equal subset sums at a fixed level and constant-distance binary designs. Preserve the distinct-weight and minimality hypotheses.

## S08

### How an exception can repeat weights

**Catalogue claim**

In a smallest noncycle a magnitude can occur on at most n−2 sites. Three identical magnitude pairs need at least eleven sites. Related cuts need at least four common levels, or eight in the stated distinct 3-by-4 case.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[rigid-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/rigid-note.pdf) · [ContactArrows.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactArrows.lean)

**Assessment** Conditional structural result.

[Tao and Vu, §1.6](https://arxiv.org/pdf/0902.2357#page=3)

A large concentration of signed sums can force additive structure. The ring problem instead requires an exact multiplicity over every parity reading. Here the mass at zero for one generic equation is 2⁻ⁿ, too small for a general inverse theorem aimed at polynomial concentration. Also S01 and S04 now give seven as the global minimum. The eleven-site lower bound under the smallest-noncycle hypothesis therefore excludes that pattern in a global minimizer. It is not an existence claim at eleven.

**Next test**

Check the six search branches and whether the repeated-weight argument still works under a weaker, deletion-minimal hypothesis.

## S09

### Integer tests for unique lifts

**Catalogue claim**

If a fully observed unique even-word section loses parity on taking integer points of its span, its reduced forest needs at least seven trees, at least three extra binary dimensions and real dimension at least n+4.

Evidence in snapshot · Written argument

[unique-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unique-note.pdf) · [limit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/limit-note.pdf)

**Assessment** Mixed result.

[Stanley, Theorems 2.1, 2.3 and 2.4](https://arxiv.org/pdf/1602.00166#page=3)

An odd integer point beyond the binary indicator span forces a rank gap by reduction of a saturated lattice. The lower bound of seven trees uses a further rigidity argument on merged arms. Excess at least three needs the two-bit exclusion by four-point relations. The n+4 dimension bound follows by adding the strict rank gap. State these as prerequisites for a possible failure.

**Next test**

Test if the forest reduction can be deduced from exact factorizations with marked cuts. Distinguish an actual sign span from a larger ambient kernel.

## S10

### Can unique lifts lose global parity with every arm observed?

**Catalogue claim**

At seven sites the classification excludes parity loss. Through ten sites a failure would require binary excess at least four. A hidden-arm construction loses parity even with unique visible lifts. It does not cover all even words once the hidden arms are paired too.

Evidence in snapshot · Written argument

[columns-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/columns-note.pdf) · [seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf) · [unique-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unique-note.pdf) · [direct-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/direct-note.pdf) · [paired-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf) · [join-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf)

**Assessment** Open question.

[Stanley, §2](https://arxiv.org/pdf/1602.00166#page=3) and [the project’s ten-site argument, Theorem 2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf)

Smith form detects a gap for a given matrix. It cannot decide whether all complete paired sections have the desired parity. The lower-dimensional exclusions and a hidden-arm counterexample address different hypotheses. Pairing the hidden arms changes the set of reports that must be covered. Leave the unrestricted fully observed problem open.

**Next test**

Check any proposed counterexample against all corners of its real span, exact uniform even readings and the absence of unreported signs.

## S11

### Six-row obstruction to odd halving

**Catalogue claim**

When every pinned solution has even weight, six rows with even columns and total weight not divisible by four require at least sixteen arms. A missing antipodal class allows a signed half-sum. This is separate from the six sample rows in the seven-site example.

Evidence in snapshot · Lean component

[ContactSixRows.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSixRows.lean) · [unique-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unique-note.pdf)

**Assessment** Partial overlap.

[Elkies and Kominers, §1.1](https://arxiv.org/pdf/0902.1942#page=1) and [the project’s §8](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

Weight divisibility is standard for binary codes. The pinned solution set in this result need not be linear. A missing antipodal column pattern permits a signed half-sum inside the real section. This forces the sixteen-pattern bound in the Lean statement. In the separate even-length, constant-product setting the written argument excludes 16 and 18 as well, then realizes 20. Its twelve sign points do not satisfy the full paired hypothesis.

**Next test**

Compare with parity trades and divisible point sets. Keep the six witness rows of S02 distinct from a six-row divisibility failure.

## S12

### How wide can one slice be?

**Catalogue claim**

A nonzero function of Walsh degree at most d supported on one affine slice of a sign cube forces the defining equation to involve at most 2d coordinates. Thus a plane in a k-plane cover with a point covered only by that plane uses at most 2(k−1) coordinates. This bound follows from the Linial–Radhakrishnan theorem. Fix the unused coordinates where the function is nonzero. The remaining polynomial has degree at most d and lies on a hyperplane with every coefficient nonzero. Apply the theorem in those coordinates. For the cover, multiply the other k−1 forms.

Evidence in snapshot · Lean component

[ContactSlices.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSlices.lean)

**Assessment** Prior theorem implies claim.

[Linial and Radhakrishnan as restated by Ivanisvili, Klein and Vershynin, Theorem 4, p. 2](https://arxiv.org/pdf/2310.13277#page=2)

Fix every coordinate missing from the linear form at a point where the polynomial survives. All remaining coefficients are nonzero. The cited theorem forces the remaining dimension to be at most twice the polynomial degree. For a hyperplane with a private point use the product of the other defining forms. This gives 2(k−1) directly.

**Next test**

Credit the result and separate the incidence proof, Lean verification and application in the ring reduction.

## S13

### All seven-site families

**Catalogue claim**

On seven paired sites, sign points of real linear subspaces giving one opposite pair per even report and none per odd report fall into exactly three classes under switches, arm exchanges and site permutations. These are the cycle and two hyperplanes. The classification uses a written reduction and exhaustive search, with no cutoff on coefficient size.

Evidence in snapshot · Written argument + Finite evidence

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf) · [columns-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/columns-note.pdf)

**Assessment** Candidate classification.

[Groenland and Johnston, Theorems 1 and 9](https://arxiv.org/pdf/1810.02729) and [the seven-site census, Theorem 2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

Cardinality results do not give equivalence under switches, within-site exchanges and site permutations. For one hyperplane 19 two-site projections have size 16 and two have size 14. For the other all 21 have size 16. We verified these invariants and absence of locked columns, distinguishing both from each other and from a cycle. This proves at least three classes. Exactly three additionally requires the full coefficient-space exclusion.

**Next test**

Reconstruct the initial cut representatives without the original enumerator. Audit each search rejection under the precise symmetry group.

## S14

### Can you recover the pairing from just the weights?

**Catalogue claim**

For each of the two exceptional lists of fourteen magnitudes exactly sixteen matchings of labelled arms fit. They differ by exchanging equal weights. The unordered weight pairs are forced in each example.

Evidence in snapshot · Finite evidence

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

**Assessment** Checked instance.

[Knuth, exact cover, p. 3](https://arxiv.org/pdf/cs/0011047#page=3) and [the seven-site note, p. 3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf#page=3)

We checked all 135,135 perfect matchings on 14 labelled arms for each weight list. A pair detects a difference of two pinned rows when the two entries in the difference disagree. A matching works exactly when its pairs collectively detect every nonzero difference, since the total parity is fixed and there are 64 representatives. This coverage may overlap. The matching constraint covers arms exactly once. Sixteen matchings worked in each instance, all with the same multiset of weight pairs.

**Next test**

Keep as exact inverse examples. A more general theorem would need hypotheses making equal-weight exchanges the only ambiguity.

## S15

### An Euler trail forces the cycle

**Catalogue claim**

Make a graph with coefficient magnitudes as vertices and paired sites as edges. An Euler trail forces a signed cycle under the unique parity assumption. With two trails and four distinct endpoint magnitudes the two nontrivial rows force at least four common links between maximal fixed sets.

Evidence in snapshot · Written argument

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

**Assessment** Candidate rigidity theorem.

[Traldi, Euler systems and circuit partitions, §§1–2](https://arxiv.org/pdf/1204.0482) and [the seven-site note, Propositions 1–2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf#page=5)

The coefficient graph has one edge for each site between its two magnitudes. Trail decomposition is elementary. The step that needs the sign model is that the free prefix bits must partition into subcubes with compatible multiplicities. A single trail then forces the entire solution family to be a cycle. The two-trail bound also imposes distinct endpoints and nontrivial rows. The cited four-regular graph work is background for the different graph in S17.

**Next test**

Search signed partition identities obtained by trail cancellation. Check the two-trail bound with and without nontriviality.

## S16

### Sharp degree under composition

**Catalogue claim**

Pair independent antipodal factors of at least four rows each into n sites. Assuming unique even reports up to reversal, m factors force degree at most n−2m+1 for every pinned arm in independent report bits. A chain of m seven-site copies reaches 5m+1. Lean checks the local functions and chain identities.

Evidence in snapshot · Lean component + Written argument

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf) · [ContactSevenChain.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSevenChain.lean)

**Assessment** Prior bound with candidate attainment.

[Carlet, Proposition 3, equation (14), p. 5](https://eprint.iacr.org/2020/372.pdf#page=5) ([record](https://opencryptology.org/2020/372)) and [the chain, §6](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf#page=11)

Unique lifting gives exactly 2ⁿ rows. Independent factor sizes multiply to 2ⁿ, so each size is a power of two. The four-row minimum makes each a multiple of four. For a factor with a arms, its indicator polynomial over the binary field has degree at most a−2. The top coefficient is the parity of its size, and each next coefficient counts points with one coordinate zero. Both vanish by antipodality and size divisible by four. Product indicators thus have degree at most 2n−2m. Use n−1 independent readings and a pin as n linear input coordinates and complete to an invertible linear coordinate system. The indicator is now the graph of a map on n bits. The coefficient of all output variables except j in Carlet’s expansion is 1+Fⱼ. Thus deg Fⱼ ≤ 2n−2m−(n−1). Returning to the arms and fixing the pin preserves the upper bound. The chain attaining 5m+1 for n=7m is the substantive construction.

**Next test**

Check prior examples attaining this bound subject to the paired linear map. Credit the degree inequality as a deduction from the classical graph formula.

## S17

### One circuit decides which connections work

**Catalogue claim**

A four-port block has two fixed transitions. After pairing ports across copies, unique even lifting is equivalent to one alternating circuit of transitions and pairs. Every connected four-regular multigraph can occur. The span has dimension 13 per copy.

Evidence in snapshot · Written argument

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

**Assessment** Established method with construction.

[Traldi, Definitions 1 and 5 and Theorem 12](https://arxiv.org/pdf/1204.0482) and [the transfer rule, §7](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf#page=13)

Once the two transition sums are fixed, binary propagation gives two orientations per circuit. One circuit is the condition for a single global ambiguity. Constructing a transition system from an Euler tour of a connected four-regular graph is classical. The specific contribution is a real hyperplane giving a cubic law, unique interiors, and the integral generation certificate. My table from all 128 solutions gave one interior per allowed port assignment.

**Next test**

Look for the same two-transition device among signed weighted sums. Keep the circuit criterion separate from the determinant certificate.

## S18

### Interlacing changes the inverse degree

**Catalogue claim**

Follow that single circuit. Each block name appears twice. If any two names alternate, the maximum pinned degree is exactly eight. If none do, it is exactly six.

Evidence in snapshot · Written argument

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

**Assessment** Candidate degree dichotomy.

[Traldi, Definition 1, p. 2](https://arxiv.org/pdf/1204.0482#page=2)

Alternation of two block names in a double-occurrence word is precisely interlacement. The claim that it changes the maximum degree from six to eight uses the local cubic law. Two appearances contribute only a linear remainder. One contributes an uncancelled cubic on other variables, which multiplies a degree-five coefficient. I inverted all 8,192 inputs for each of AABB and ABAB and took the Boolean Möbius transform. The maximum degrees were six and eight. These two cases do not prove the general theorem.

**Next test**

Seek earlier nonlinear transfer results on double-occurrence words. Verify the extremal monomial persists for every pin and omitted edge.

## S19

### Detecting loss of parity by congruences

**Catalogue claim**

After switching to include the all-positive row, an odd annihilator modulo eight exists exactly when half the weight modulo two is linear on the negative indicators. A failure gives an explicit odd integer point. Passing modulo eight alone is inconclusive. Existence modulo every power of two suffices.

Evidence in snapshot · Written argument

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

**Assessment** Elementary implication.

[Stanley, §2, Smith decomposition](https://arxiv.org/pdf/1602.00166#page=2) and [the sign-specific calculation, §8](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf#page=15)

With all-positive and all-negative rows present write s=1−2b and w=1+2v. Subtract the all-positive equation modulo eight to obtain v·b = wt(b)/2 modulo two. The all-negative indicator lets one adjust a coefficient by four to satisfy the reference equation. Failure of linear consistency gives a binary dependency whose integral half-sum has odd total. At all powers of two, clear the denominator of any rational row expression and test one power above its two-adic valuation. Conversely a primitive lattice basis extends to an integral basis, supplying an all-odd annihilator if the lattice has only even totals.

**Next test**

Treat as a useful diagnostic. Passing only modulo eight leaves higher denominators unresolved.

## S20

### No rank gap at excess three through ten sites

**Catalogue claim**

The binary excess t is the rank of all negative indicators over the two-element field minus the number n of sites after switching. At t = 3 and n ≤ 10 the real sign span has dimension n+3. Any loss of integer parity through ten fully observed sites requires t ≥ 4. Lean covers local six-row lemmas. The ten-site exclusion uses the two doubled-label plane types.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf) · [paired-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf) · [ContactSixRows.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSixRows.lean) · [ContactSextetMatch.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSextetMatch.lean)

**Assessment** Candidate finite exclusion.

[Stanley, Theorem 2.4](https://arxiv.org/pdf/1602.00166#page=3) and [paired sections, Theorems 1–2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf)

Smith form accounts for rank reduction. It does not exclude a gap under the paired-sign constraints. The first seven-site paper stops with a conditional ten-site case. The later proof handles the two doubled-label types at ten sites. This uses specific occupancy bounds with a required count of 256. It says nothing about higher excess at ten sites.

**Next test**

Independently check the bounds 241 and 228 and the reduction to those two types before relying on the endpoint.

## S21

### A size bound using only free subdivisions

**Superseded bound.** See the stronger 145-site result with its hypotheses below.

**Catalogue claim**

With unique even lifting and fixed binary excess t, at most 240t² − 40t + 28·2ᵗ − 10 sites remain after suppressing freely reversible shared signs. Suppression preserves the integer parity question. At t = 3 the bound is 2,254. Lean supports a cover lemma used in the argument.

Evidence in snapshot · Lean component + Written argument

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf) · [ContactSlices.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSlices.lean)

**Assessment** Catalogue needs revision.

[Mirandola and Zémor, Theorem 3.3](https://arxiv.org/pdf/1501.06419#page=7), [the seven-site note, Theorem 4](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf#page=26) and [paired sections, Theorem 7](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf)

The catalogue gives 2,254 at excess three. The linked seven-site paper already gives 231 and the later paired paper gives 145. Standard Kneser bounds control the product-code dimension through its stabilizer. The project’s additional demand is a pair of arms on distinct sites that agree on every solution and reverse freely, so they can be suppressed without redrawing the other pairs or changing the odd-sum question.

**Next test**

Use 145 as the stronger cited bound at excess three. Re-derive the general formula from §12 before reusing the catalogue polynomial. Check whether later specialized arguments use additional hypotheses.

## S22

### A product constraint for two lists

**Catalogue claim**

Every site joins two independent antipodal linear sign families A and B. If their componentwise products cover one parity class uniquely up to reversal and A has 2k rows, the length is at most 2k. At k = 8 and length at least twelve, only identity and global reversal preserve B by sign changes.

Evidence in snapshot · Written argument + Finite evidence

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

**Assessment** Prior bound with candidate refinement.

[Venkitesh, Theorem 1.5(b), p. 4](https://arxiv.org/pdf/2107.10385#page=4) and [the seven-site note, Proposition 5](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

After switching, take one representative of each of the k antipodal pairs of A. Translate one generic defining hyperplane for B by its sign pattern. Their union on the cube is precisely one parity class. This is a proper cover in the paper’s terminology. At even length m, the formula for either parity gives m/2, hence m ≤ 2k. The stronger conclusion about the sign stabilizer of B at k=8 and m≥12 uses the separate real product structure.

**Next test**

Credit the length bound as a consequence. Search the stabilizer conclusion in the literature on periodic binary factorizations.

## S23

### A twelve-arm obstruction

**Catalogue claim**

For two independent antipodal linear sections with corresponding arms paired across the two lists, suppose every even twelve-bit reading lifts uniquely up to reversal and no odd reading occurs. If the first list has sixteen rows, every integer point in its real span has even sum.

Evidence in snapshot · Written argument + Finite evidence

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

**Assessment** Candidate finite obstruction.

[Dinitz, §1 on full-rank tilings](https://www.cs.jhu.edu/~mdinitz/papers/tiling.pdf) and [the seven-site note, Proposition 6](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

Quotient the even group by global reversal to get an ordinary binary factorization. A general tiling result does not impose that both factors come from whole real sign sections, or constrain the saturated lattice of a chosen lift. The conclusion here concerns the first sixteen-row factor on twelve coordinates. It makes no general assertion about the second factor or arbitrary products.

**Next test**

Reconstruct the finite profiles from the quadratic form on the even code modulo reversal. Check the first factor before drawing conclusions about a join.
