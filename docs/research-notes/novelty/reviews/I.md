# I · Inverse problems for ring descriptors

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

These results concern the specified forward readers with the stated atom correspondence, valences, duplicates, isotope assumptions and stereogenic sites. Indexed hand words, molecular configuration classes, printed sequences and preferred IUPAC names are different objects. The [Blue Book, P-92](https://iupac.qmul.ac.uk/BlueBook/P9.html#92) and [Hanson et al., Figs. 9–10 and Table 1](https://doi.org/10.1021/acs.jcim.8b00324) describe forward priority procedures. Their existence does not certify every reader's interpretation.

For an independent small-case check we used the uniform halogen formula. At each focus i compare hᵢ₊d=hᵢ₊₁ to hᵢ₋d=hᵢ₋₁ for d=2,…,n−1 in that order. On the first mismatch XOR the focus bit with the forward equality bit to get R=1 or S=0. When all match, equal immediate-neighbour hands give the lowercase XOR of the focus and the forward hand, other cases give absence. We enumerated every word through n=13 starting at n=3, identifying hands by rotations and complemented reversals. This checks consequences of the stated reduction. It does not independently establish the chemical premise.

## I01

### A constitutional tie is a reflection

**Catalogue claim**

In the admitted saturated ring model, two directions tie exactly when the decorated cycle admits the relevant focus-fixing reflection. Local orientation then depends on transported pendant and donor ranks.

Evidence in snapshot · Written argument

[unicyclic-constitutional-priority.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/unicyclic-constitutional-priority.md) · [substituted-ring-priority.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/substituted-ring-priority.md) · [branched-cycloalkane-stereo.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/branched-cycloalkane-stereo.md)

**Assessment** Candidate equivalence under explicit encoding restrictions.

[Blue Book P-92.1.4.2–3 and P-92.2.1.3](https://iupac.qmul.ac.uk/BlueBook/P9.html#92010403) opens rings with duplicates. [The AHU algorithm, Theorem 1](https://arxiv.org/pdf/2309.14441#page=3) already classifies rooted trees by recursively sorting their children. An uncoloured cycle has just one nonidentity automorphism fixing a given vertex, the reflection through that vertex. Colouring may eliminate it.

The [ring argument](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/unicyclic-constitutional-priority.md) needs the **ordered rows** used by the reader to retain the rooted tree. With neutral tetravalent carbon, explicit H and terminal halogens, the parent type specifies the size of each forward block. The unique phantom-terminated carbon identifies the path to closure. Equality then pairs that path and all attached trees, giving the required reflection. Unordered layer counts alone cannot certify this. [Tetrahedral parity on the resulting trees](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/branched-cycloalkane-stereo.md) adds the occurrence-specific rankings. Compare earlier chemical digraph canonical forms with the same valence and phantom conventions.

**Next test**

Compare earlier chemical digraph canonical forms with the same valence and phantom conventions.

## I02

### The exact threshold for a collision

**Catalogue claim**

For the eight specified simple substituents, some inequivalent assignments have identical indexed output exactly when at least eight sites are active and at least two distinct constitutional reflections fix active sites. Uniform halogen collisions start at eight and persist at every larger size.

Evidence in snapshot · Written argument

[sparse-ring-inverse.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/sparse-ring-inverse.md) · [every-size-uniform-collision.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/every-size-uniform-collision.md) · [subdivided-ring-inverse.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/subdivided-ring-inverse.md) · [complete-ring-descriptor-collisions.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/complete-ring-descriptor-collisions.md)

**Assessment** High-priority candidate classification. A prior octagon collision is explicit.

We inspected both octamethylcyclooctanes on [Mayfield, Lowe and Sayle, slide 27](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27). Their clockwise letters from the upper-left carbon are RSRRSRSS in both cases. The displayed four-against-four face split is also shared. [Blue Book P-92.5.2.2, Example 3](https://iupac.qmul.ac.uk/BlueBook/P9.html#92050202) illustrates chlorinated-ring priorities.

[The sharper result](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/sparse-ring-inverse.md) concerns CH₂ spacers and active CH sites bearing Me, NH₂, OH, F, SH, Cl, Br or I. A collision exists iff the active count A≥8 and at least two distinct substituent-preserving reflections each fix some active site. Inactive-only axes do not count. Uniform halogen witnesses [continue at every larger size](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/every-size-uniform-collision.md). In our uniform enumeration the largest number of inequivalent configurations in an indexed fibre was 1,1,1,1,1,3,2,4,3,7,5 for n=3,…,13. This supports the threshold in that subfamily without testing the all-size theorem. Seek cyclic CIP inverse results allowing spacers, nonuniform substituents and repeated axes.

**Next test**

Seek cyclic CIP inverse results allowing spacers, nonuniform substituents and repeated axes.

## I03

### What survives branching?

**Catalogue claim**

Primitive cyclic colour words give recovery up to symmetry. The converse direction of the sparse result fails for general pendant trees. A nine-axis example still has full recovery. Uniform branched rings have only quadratically many inverse-map types.

Evidence in snapshot · Written argument + Finite evidence

[primitive-ring-recovery.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/primitive-ring-recovery.md) · [branched-axis-transfer.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/branched-axis-transfer.md) · [uniform-branch-rank-window.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/uniform-branch-rank-window.md)

**Assessment** Candidate branch-specific classification.

The [Blue Book pairing procedure](https://iupac.qmul.ac.uk/BlueBook/P9.html#92050201) and [Hanson et al.](https://doi.org/10.1021/acs.jcim.8b00324) give context-specific auxiliary comparisons. A primitive cyclic colour word has at most one reflection since two would give a nontrivial rotation. [Recoverability](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/primitive-ring-recovery.md) additionally has to resolve the remaining fixed sites up to a common symmetry.

On the [nine-axis example](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/branched-axis-transfer.md) each ring carbon bears H and a binary pendant tree of 127 carbons. The reported 512 inputs give 402 singleton fibres and 55 pairs equivalent by relabelling. Thus the sparse converse does not generalize. For [uniform distinct nonstereogenic pendant trees](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/uniform-branch-rank-window.md) two expanding rank thresholds give suffixes whose symmetric difference is an interval. With D=⌊n/2⌋ this yields at most 1+binomial(D,2) complete maps up to interchanging the lowercase letters. This bounds map types, and supplies no upper bound on fibre sizes. Search for an equivalent interval description of changing duplicate ranks and determine which masks are attainable.

**Next test**

Search for an equivalent interval description of changing duplicate ranks and determine which masks are attainable.

## I04

### An inverse by disjoint binary linear systems

**Catalogue claim**

For the admitted saturated C/O/S monocycle reader, an indexed complete output splits into disjoint affine solution sets. The heterocycle study recovers the five aldohexopyranose hands. Partial inputs require retaining joint conditions.

Evidence in snapshot · Written argument + Finite evidence

[ring-affine-inverse.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/ring-affine-inverse.md) · [heterocycle-ring-recovery.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/heterocycle-ring-recovery.md) · [partial-branched-ring-stereo.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/partial-branched-ring-stereo.md)

**Assessment** Standard affine solving with a candidate chemical reduction.

[Schaefer, Lemma 3.1A](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf#page=4) and [Creignou and Hermann](https://www.sciencedirect.com/science/article/pii/S0890540196900164) give the established Boolean setting. A consistent affine system with k free variables has 2ᵏ solutions. Any finite set also has a trivial decomposition into singletons.

The [useful structure](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/ring-affine-inverse.md) is to branch only on the first decisive donor comparison for tied uppercase foci. Prior ties, the selected mismatch, the resulting sign, lowercase cases and refusal impose affine constraints on shared hand bits. A real input cannot select two different first mismatches. Intersecting these disjoint choices avoids double counting. The number of branches need not be polynomial. The [32 aldohexopyranose readings](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/heterocycle-ring-recovery.md) are a fixed-domain application. Joint constraints must survive [partial observation](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/partial-branched-ring-stereo.md). Compare inverse nomenclature software for branch size, disjointness and symmetry-aware counting.

**Next test**

Compare inverse nomenclature software for branch size, disjointness and symmetry-aware counting.

## I05

### Lowercase exactly detects achirality on odd active counts

**Catalogue claim**

In this C/O/S domain with A odd and at least three, achirality is equivalent to a lowercase entry. Its count equals the rotation stabilizer order for achiral configurations. A reflection of the constitution gives exactly 2^((A−1)/2) achiral classes, otherwise none.

Evidence in snapshot · Written argument

[odd-ring-chirality.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/odd-ring-chirality.md)

**Assessment** Candidate chemical criterion with a classical orbit count.

[Blue Book P-91.2.1.1](https://iupac.qmul.ac.uk/BlueBook/P9.html#91020101) describes the mirror behaviour of lowercase descriptors. Enumeration by symmetry has substantial precedent, including [polyheterosubstituted cycloalkane inventories](https://cs.uwaterloo.ca/journals/JIS/VOL5/Nemba/nemba6.pdf#page=2). The [new question](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/odd-ring-chirality.md) fixes one constitution with A≥3 odd active carbons, including admitted C/O/S spacers.

At a reflecting focus the auxiliary XOR 1+hⱼ+hₛⱼ makes lowercase equivalent to the plain hand pattern being reflection-symmetric there. A binary word of odd length cannot be permuted to its complement. Hence all maps carrying the mirror back are reflections, and each fixes one active site. When any such reflection exists, their count is the order of the rotation stabilizer. With r allowed rotations and a reflection, the mirror coset has r reflections each fixing 2^((A+1)/2) words after mirror composition. Its rotations fix none. Dividing their sum by 2r gives 2^((A−1)/2) achiral classes, or zero without reflections. We recovered 2,4,8,16,32,64 for the uniform odd rings 3–13 and checked the stabilizer equality for every word there. Search pseudoasymmetric-centre criteria with active count distinct from physical ring size.

**Next test**

Search pseudoasymmetric-centre criteria with active count distinct from physical ring size.

## I06

### One auxiliary bit per site leaves at most sixteen words

**Catalogue claim**

With at least five active sites each fixed by some constitutional reflection, every attainable second-donor trace has 2ᵏ indexed preimages, where k is one plus one for even size plus two for divisibility by three. With the complete letters it gives recovery for size coprime to six.

Evidence in snapshot · Written argument

[ring-second-donor-trace.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/ring-second-donor-trace.md)

**Assessment** Established circulant algebra with a candidate trace reduction.

[Godsil, §4.6](https://www.math.uwaterloo.ca/~cgodsil/quagmire/Fields24/pdfs/LA2.pdf#page=57) describes circulants by polynomial multiplication modulo xᴬ−1. The [critical molecular step](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/ring-second-donor-trace.md) requires A ≥ 5 and, for each active carbon, a constitutional reflection fixing that carbon. Different sites may use different reflections. Comparing the second active donor with the first on each arm cancels occurrence constants, giving tᵢ=hᵢ₋₂+hᵢ₋₁+hᵢ₊₁+hᵢ₊₂ over F₂. Spacers are skipped.

Up to a cyclic shift the multiplier is (x+1)²(x²+x+1). Its gcd with xᴬ−1 has degree 1+[2 divides A]+2[3 divides A], including repeated roots when A is even. Each attainable trace therefore has 2,4,8 or 16 indexed preimages. We obtained those exact sizes for A=5,…,13. For A coprime to six, the only residual choice is global complement. An uppercase letter distinguishes it and, when only lowercase and absent letters occur, the argument needs I05 plus exclusion of an entirely absent array. Check comparison-trace reconstruction in chemical algorithms and alternative flag sets on asymmetric rings.

Additional reference · [Blue Book P-92.5.2.1](https://iupac.qmul.ac.uk/BlueBook/P9.html#92050201)

**Next test**

Check comparison-trace reconstruction in chemical algorithms and alternative flag sets on asymmetric rings.

## I07

### Recovering what final letters omit

**Catalogue claim**

One focus and a complete occurrence arm recover an admitted monocycle. Two suitable carbon roots recover tagged hands under outward-tree conditions. A bicyclic study identifies the paths that carry the missing observations.

Evidence in snapshot · Written argument + Finite evidence

[one-arm-ring-certificate.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/one-arm-ring-certificate.md) · [two-root-ring-recovery.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/two-root-ring-recovery.md) · [multiple-cycle-occurrences.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/multiple-cycle-occurrences.md)

**Assessment** Candidate coverage theorems for a specified auxiliary record.

[The Blue Book](https://iupac.qmul.ac.uk/BlueBook/P9.html#92010403) and [Hanson et al.](https://doi.org/10.1021/acs.jcim.8b00324) already use occurrence-dependent descriptors. A strict occurrence letter differs from the physical hand by a known permutation parity. The [one-arm result](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/one-arm-ring-certificate.md) requires the final focus outcome and every active nonfocus occurrence through the full arm. If the focus is absent, a reflection exchanges its two possible hands while fixing the recovered rest, giving one molecular class.

The [two-root result](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/two-root-ring-recovery.md) concerns separately tagged carbons and explicit outward-tree hypotheses. Tagged ring carbons have different off-cycle trees. Tagged branch carbons have three different outward trees. A second cyclic carbon must exist if needed. The [bicyclic extension](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/multiple-cycle-occurrences.md) separates reachability in G−f from strict rank at each reached occurrence. A component path alone is insufficient. Compare rooted stereochemical reconstruction algorithms recording full paths, especially repeated visits.

**Next test**

Compare rooted stereochemical reconstruction algorithms recording full paths, especially repeated visits.

## I08

### How many extra relative readings suffice?

**Catalogue claim**

One absolute orientation plus a connected set of face relations can recover a configuration. Some uniform octagon outputs need two extra relations. A 48-site output permits 1,287 configurations requiring eleven observations. A weight-constrained 210-case family needs eight.

Evidence in snapshot · Written argument + Finite evidence

[ring-configuration-recovery.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/ring-configuration-recovery.md) · [minimum-octagon-face-observations.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/minimum-octagon-face-observations.md) · [exact-48-ring-descriptor-inverse.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/exact-48-ring-descriptor-inverse.md) · [weight-constrained-ring-observations.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/weight-constrained-ring-observations.md)

**Assessment** Candidate bounds for restricted queries.

[The comparison-query literature](https://www.renyi.hu/~patkos/gyulla13.pdf#page=2) uses the same graph of paired objects, often with a majority objective. Relative XOR values on a connected graph leave one global bit, removed by an absolute hand. An [octagonal fibre](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/minimum-octagon-face-observations.md) can require two comparisons even with just two classes because different indexed embeddings of one class can cover both answers. In the [48-site case](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/exact-48-ring-descriptor-inverse.md) 1,287 configurations imply at least eleven binary answers. The reported adjacent decision tree meets this. Adjacent questions fixed beforehand need fifteen.

The [known-weight panel](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/weight-constrained-ring-observations.md) has a broader mathematical target. For q bits of weight k, allow pair XORs and comparisons to a fixed zero. Set s=min(k,q−k). The minimum fixed size is q−⌊q/(s+1)⌋ for s even and q−⌊(q+2)/(s+2)⌋ for s odd. The kernel consists of flips of ungrounded components. A forbidden union has positive even size at most 2s. Thus each even component and every pair of odd components must use at least 2s+2 vertices. The component packing gives eight probes for q=10,k=4. At central weight, pure pair queries cannot break complement symmetry. Search constant-weight codes under weight-one and weight-two parity measurements for an exact match.

Additional reference · [Mayfield et al. slide 27](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27)

**Next test**

Search constant-weight codes under weight-one and weight-two parity measurements for an exact match.

## I09

### Chirality and remote bits can disappear

**Catalogue claim**

Complete uppercase sequences can span achiral and chiral configurations. A fixed 16-carbon ring can lose arbitrarily many pendant bits as the side chains grow. In a two-ring family the central alkene retains a twofold donor ambiguity.

Evidence in snapshot · Written argument + Finite evidence

[chirality-from-ring-descriptors.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/chirality-from-ring-descriptors.md) · [stereogenic-pendant-ring-inverse.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/stereogenic-pendant-ring-inverse.md) · [two-ring-alkene-inverse.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/two-ring-alkene-inverse.md)

**Assessment** Explicit octagonal precedent with candidate scalable extensions.

The two [2017 drawings](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27) already imply the mixed-chirality warning. In the project frame 00011110 and 00101110 both yield RSRRSRSS. The first maps to its complement by a rotation. The second admits neither a rotation to its complement nor a reflection preserving it. My enumeration gave a third matching word 00011101 in the reflected class of the second. The [larger construction](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/chirality-from-ring-descriptors.md) obtains at least 4ᵐ configurations for a single output on 48m ring carbons.

The [16-carbon core](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/stereogenic-pendant-ring-inverse.md) uses early ring decisions to hide 16b donor bits as the pendants grow. The pendant sites themselves retain readable letters. Only ring output is fixed. In the [two-ring alkene](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/two-ring-alkene-inverse.md), identifying both tie masks reduces all remaining comparisons to cross-ring XORs. A common complement survives, implemented by reversing the first donor on each arm. The twofold conclusion assumes indexed donor interventions and a fixed carrier frame. Search output-fibre bounds requiring all ring decisions to depend on stereo and preserving addressable donors.

Additional reference · [Blue Book P-92.5.2.2](https://iupac.qmul.ac.uk/BlueBook/P9.html#92050202)

**Next test**

Search output-fibre bounds requiring all ring decisions to depend on stereo and preserving addressable donors.

## I10

### Pairwise feasibility and fixed local hand both mislead

**Catalogue claim**

Every pair of three specified fluorocyclobutane requirements can occur while all three cannot. A fixed pentachlorocyclopentane hand can give R, S, r, s or no descriptor as other hands change.

Evidence in snapshot · Written argument + Finite evidence

[joint-branched-ring-stereo.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/joint-branched-ring-stereo.md) · [five-descriptors-at-one-ring-carbon.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/five-descriptors-at-one-ring-carbon.md)

**Assessment** Candidate finite chemical witnesses.

[The priority rules](https://iupac.qmul.ac.uk/BlueBook/P9.html#920502) determine the descriptor from the local hand and a potentially nonlocal ranking. [Relational consistency theory](https://s3.us.cloud-object-storage.appdomain.cloud/res-files/500-jacm83a.pdf#page=10) already distinguishes local compatibility from simultaneous satisfaction. These three tests ask whether each pair has a witness, weaker than equality of projections on overlaps.

For the [fluorocyclobutane triple](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/joint-branched-ring-stereo.md) r at 0, R at 1 and r at 2, the independent uniform reduction gave four witnesses per singleton, 1,2,1 for the respective pairs and zero for the triple. With [pentachlorocyclopentane](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/five-descriptors-at-one-ring-carbon.md), fixing h₀=h₂=0 still gave R,S,r,s and absence among eight completions. These counts check the stated model. Search for smaller or earlier examples under the identical saturated-ring assumptions.

**Next test**

Search for smaller or earlier examples under the identical saturated-ring assumptions.

## I11

### Reading an alkene word with a tetrahedral probe

**Catalogue claim**

For the repeating polyene model the two directions at a halogen probe differ under Rule 3 precisely when the two directional geometry words differ. The mixed-site reader orders arms with multiple stereochemical rules on one cycle.

Evidence in snapshot · Written argument + Finite evidence

[ring-alkene-geometry-words.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/ring-alkene-geometry-words.md) · [mixed-rule-ring-order.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/mixed-rule-ring-order.md)

**Assessment** Candidate inverse families built from established rule precedence.

[Blue Book P-92.4.2.1–2](https://iupac.qmul.ac.uk/BlueBook/P9.html#920402) already compares double-bond geometry and treats an opened ring. The [repeating polyene probe](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/ring-alkene-geometry-words.md) makes opposite scans at one F/Cl gap compare Z ahead of E until the midpoint. Palindromic ties follow directly. The sharper inverse construction freely concatenates 00000101 and 10001101. All gap winners agree regardless of neighboring blocks, leaving at least 2ᵏ/(2k) configurations for k blocks after relabelling. Each focus probe is a different substituted structure.

The [mixed model](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/mixed-rule-ring-order.md) realizes p geometry bits, then 2h−1 likeness bits and finally an absolute donor bit. Rule order is established. The specific proof must show that return occurrences preserve the donor rankings and cannot insert a further decision. Compare circular-word reconstruction from signs of opposite lexicographic scans and from first mismatch depths.

**Next test**

Compare circular-word reconstruction from signs of opposite lexicographic scans and from first mismatch depths.
