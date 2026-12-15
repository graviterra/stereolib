# P · Local shape, contacts and subdivision

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

P01–P02 concern [Signed bends and mirror motion](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/puckering-note.pdf). P03–P06 compare the [staggered diamond model](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/diamond-note.pdf) with [free torsions](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/flex-note.pdf). A sign refers to a specified ordering of sites. The validity of a geometric pattern and the assignment of a chemical descriptor are separate questions.

## P01

### Every allowable bend-sign pattern near a convex ring

**Catalogue claim**

At fixed edge lengths near any strictly convex planar polygon, the exact ternary patterns are all zero or at least four cyclic changes after deleting zeros. Zeros are maintained exactly. One may fix up to n−3 bond angles, or all diagonals of one triangulation.

Evidence in snapshot · Written argument

[puckering-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/puckering-note.pdf)

**Assessment** The linear sign criterion, including the converse with prescribed zeros, has a direct prior theorem. The local realization with the extra metric constraints is the candidate contribution.

[Craizer and Pesco, Theorem 5.1, p. 11](https://arxiv.org/pdf/1812.01086#page=11) prove the lower bound for a generic spatial polygon with a convex radial projection. Their genericity excludes four successive coplanar vertices. A strictly convex orthogonal projection remains convex when replaced by a sufficiently distant perspective view. This covers the nonzero necessity case. [Tabachnikov, Theorem 1](https://jasoncantarella.com/downloads/The%20American%20Mathematical%20Monthly%202000%20Tabachnikov.pdf#page=3) concerns exact generic systems of lines on a plane polygon. Neither is the strongest precedent for the converse.

The closer match is [Karp and Williams, Lemma 3.7(ii), p. 11](https://arxiv.org/pdf/1608.08288#page=11). Let V be the row space of the three-row matrix of columns (1,uᵢ), with uᵢ the ordered polar vertices in the note. All ordered three-column minors have one strict sign by convexity. Choose the planar orientation to make it positive. The lemma gives **exactly** the zero vector and every ternary sign pattern with at least three linear sign changes after ignoring zero entries, as the signs of vectors in V⊥. Closing the sequence adds one change precisely when the linear count is odd. Hence this is exactly the note's four cyclic changes. The lemma realizes all specified zeros. The familiar four-column case is [Galashin and Postnikov, Lemma 3.2](https://www.math.ucla.edu/~galashin/papers/separation.pdf#page=10).

What the ring argument adds on pp. 1–2 is a geometric identification of V⊥ via differences of successive affine height interpolants, then a nonlinear lift. With h nonzero positions the supported kernel has dimension h−3, so the imposed zero-volume equations have independent height derivatives after removing three rigid height modes. The independent length and extra angle or triangulation rows act in the planar variables at the flat reference. The implicit function theorem then yields a path with **exact lengths and exact zero bends** and with the required first-order nonzero signs. Holding the projection fixed and holding the lengths fixed are separate constructions. Search for an earlier linkage or polygonal bending theorem proving this simultaneous local lift for arbitrary strictly convex references, including the optional n−3 angle constraints. A broad claim to the four-change criterion alone would miss the direct linear precedent.

**Next test**

Search simultaneous local lifts with prescribed lengths, zero torsions and chosen angles or triangulation diagonals.

## P02

### Mirror paths and a sharp count of signed measurements

**Catalogue claim**

For the parallel-arm systems the local minimum is b−1+min rᵢ. Nonplanar paths to the mirror exist exactly from two such measurements. On a five-site model an isotope removes the exchange making an intermediate achiral.

Evidence in snapshot · Written argument + Finite evidence

[puckering-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/puckering-note.pdf)

**Assessment** Candidate combination of a linkage model with a sharp measurement count. Several central ingredients have direct precedents.

[Borcea and Streinu, Propositions 2 and 7, Theorem 11](https://arxiv.org/pdf/0812.1375#page=5) already derive the hinge-chain endpoint Hessian and characterize the order of intersections for flat minima. [Blanc and Shvalb, §3, especially Proposition 3.8](https://arxiv.org/pdf/1112.2334#page=9) use pullbacks of work maps and quadratic-cone singularities. Geometric chirality and the possibility of chiral paths between mirror poses have a long history, including [Buda and Mislow](https://doi.org/10.1016/0166-1280%2891%2985239-4).

Theorem 2 on p. 7 specializes to b convex arms with fixed internal angles and rᵢ unlocked internal dihedrals. Locally there are b−1 relative rotations, together with vectors of equal norm in the arm spaces. Choosing a smallest arm gives an upper bound d = b−1+min rᵢ. Isometrically embedding its coordinates in every arm gives an antipodally symmetric d-ball, so the Borsuk–Ulam lower bound follows directly. The distinctive features are attainment by actual consecutive four-site volumes and a mirror path through nonplanar states for every sufficiently nearby nonplanar point when d ≥ 2. The five-site isotope example on p. 4 separately concerns rigid achirality under a relabelling. Without the mark u = v is achiral. With it only the origin remains achiral. Next compare equivariant indices of multi-arm linkage spaces and optimal pseudoscalar families. Separate labelled mirror separation from a test after all chemical symmetries.

**Next test**

Compare equivariant indices and minimum separating pseudoscalar families. Keep labelled and unlabelled claims distinct.

## P03

### A sharp clearance transition on the diamond lattice

**Catalogue claim**

Above the stated H–H threshold, the rigid model permits one junction word and its complement and has polynomial recognition. With free methyls at strict clearance there are at most 12 terminal methyls and 16 words, both attained.

Evidence in snapshot · Written argument + Finite evidence

[diamond-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/diamond-note.pdf)

**Assessment** Existing embedding algorithms and steric screens, with a candidate quantitative classification in the stated model.

[Smith, JCP 42, 1162–1166, abstract](https://doi.org/10.1063/1.1696097) reports enumerating diamond-lattice polymethylene rings through 18 bonds with both hydrogen and carbon overlaps excluded. [Eppstein, Theorems 1–2, pp. 4–5](https://arxiv.org/pdf/0807.2218#page=4) supplies the coherent cut and width criteria for an isometric diamond embedding. Isometry only requires some shortest path in the set for each pair. The contact argument in Theorems 1 and 4 here forces the entire coordinate box intersected with the lattice, a stronger closure.

For 154 pm C–C and 109 pm C–H, h*² = 35,656 pm². Above this cutoff the rigid staggered model gives at most a word and its complement. With independently turning methyls, Theorems 7–8 instead restrict the core, eligible outward slots and simultaneous conflicts. The sharp 12-leaf and 16-word limits refer to this second model. Neither bound counts unlabelled stereoisomers. Next obtain Smith’s full contact parameters and compare exact extremal statements for arbitrarily branched fragments. The older abstract alone does not settle the thresholds.

**Next test**

Compare detailed contact rules and arbitrary branching in earlier enumerations.

## P04

### Eight sites can be jointly impossible

**Geometry correction.** The flexible branch supplies the positive witnesses. See the distinction from chair conformations below.

**Catalogue claim**

One staggered ring has 1,088 indexed placements and 254 of 256 words though every seven-site pattern works. The two exclusions survive free methyl rotation. A chair construction yields a not-all-equal relation on a specified free-torsion interval.

Evidence in snapshot · Written argument + Finite evidence

[diamond-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/diamond-note.pdf) · [flex-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/flex-note.pdf)

**Assessment** Candidate construction in two distinct geometries. Abstract projection failure for this Boolean relation is immediate.

The [1965 study by Smith](https://doi.org/10.1063/1.1696097) already reaches the same length of unbranched ring. The eight methyl positions in the diamond note, p. 6, create a different question. At h ≥ h* the 1,088 indexed placements yield every word except 00000110 and its complement. The two exclusions remain when methyls can rotate but the carbon arrangement stays staggered. After complementing two chart bits this is the ordinary not-all-equal relation. Its projections onto seven coordinates are necessarily full.

For the separate six-ring model, [O’Hara, Theorem 3.1 and Corollary 3.2](https://arxiv.org/pdf/1105.5046#page=7) already classify the ideal ring continuum. The flexible note's Theorem 1 adds the contacts, independently rotating methyls and identification (x,y,z,x) at 212–216 pm. A precision correction is warranted. The positive high-clearance witnesses on p. 3 use p = 40/27 on the **flexible branch**. Chairs have p = 2 and enter the exclusion argument. Describe this as a free-torsion six-ring construction. The eight-site result belongs to the staggered-carbon setting. The flexible 18-ring admits all 256 words when different backbones are allowed. Next compare the decorated examples with exhaustive rotamer tables using the same contact inequalities.

Additional reference · [O’Hara Cor. 3.2](https://arxiv.org/pdf/1105.5046#page=8)

**Next test**

Replace the chair wording for the flexible witnesses and check decorated-ring rotamer tables.

## P05

### Minimum backbones as a covering problem

**Catalogue claim**

For H from 188.8 to 200.5 pm in the specified flexible model one backbone carries at most 192 words, and two suffice for all 256. For separated pairs at the narrower interval the first six cover numbers are 2, 3, 4, 7, 10 and 15.

Evidence in snapshot · Written argument + Finite evidence

[flex-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/flex-note.pdf)

**Assessment** Established discrete covering problem, candidate geometric reduction and small exact optima requiring a separate priority check.

The discrete quantity is exactly T(k,4,3), covering the discrete four-symbol torus with translates of a three-symbol cube. It is also the total domination number of the direct product of k copies of K₄. [Bogdanov, Grigoryan and Zhukovskii, Lemma 2, p. 4](https://arxiv.org/pdf/2112.12202#page=4) identify the continuous and discrete covering numbers for rational sides. [Barnes and Jaffe, §1 and Theorem 1.1](https://arxiv.org/pdf/2608.16883#page=1) record the general probabilistic upper bound, which with volume already implies the exponential rate 4/3 here. Their stronger asymptotic result takes cube side **two**, whereas the relevant side is **three**. Do not transfer it by changing q alone.

The flexible note's Theorem 3 gives an 18-ring capacity of 192 and cover number two for 188.8–200.5 pm. Theorem 5 gives exact equivalence to the box problem for widely separated pairs in the smaller 188.8–198 pm interval. The sharper claim is that a single feasible backbone for each prescribed box can be built. For Theorem 6 we independently tested every target against the listed covers of sizes 7, 10 and 15 in dimensions 4–6. Their minimum coverage is one, attained by 60, 190 and 636 targets. This checks the upper bounds. The exclusion of fourteen rows needs the separate computer-assisted argument. Next search exact total-domination tables, inverse football-pool problems and discrete torus covering databases, concentrating on T(6,4,3). Avoid claiming the general covering model or the exponential rate as discoveries.

**Next test**

Check T(6,4,3) and direct-product total domination databases. Review the exhaustive exclusion of 14 separately.

## P06

### Subdivision with prescribed local hands and spatial type

**Catalogue claim**

At the lattice threshold every sufficiently large even uniform length works for graphs of maximum degree four. With flexible torsion and the note’s clearance hypotheses, arbitrary sufficiently large independent lengths preserve any given tame embedding and prescribed junction signs.

Evidence in snapshot · Written argument

[diamond-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/diamond-note.pdf) · [flex-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/flex-note.pdf)

**Assessment** Strong candidate for a simultaneous realization theorem under the particular metric and torsion constraints.

[Yoo, Lee and Oh, Theorem 1, p. 3](https://arxiv.org/pdf/1806.09720#page=3) give a cubic-lattice stick bound for spatial graphs with their stated vertex-degree conventions. The construction preserves spatial type but allows unequal stick lengths and cubic turns. [Frayer and Schafhauser, abstract](https://doi.org/10.1142/S0218216512500599) treat equilateral, equiangular unknots. These are relevant separate precedents.

Theorem 9 in the diamond note treats a connected simple graph of maximum degree four on n ≥ 2 vertices with m edges, every junction word and any **common even** length L ≥ 48n+12m+80, with h = h*. It makes no promise of a prescribed spatial type. Theorem 4 in the flexible note takes a prescribed tame embedding and every sufficiently large set of **independent** subdivision lengths, with exact tetrahedral angles, C–C and C–H exclusions, departures below 8t degrees and h² > 35656 + (202²−35656)t² for 0 < t ≤ 1. Here the required length may depend on the embedding and t. The two results have different quantifiers. Next check knot and spatial-graph universality under simultaneous equal-edge and fixed-angle constraints, then see whether hydrogen clearance and uniform control of small torsions survive any earlier construction.

**Next test**

Check spatial graphs with equilateral equiangular subdivisions before assessing priority for the simultaneous constraints.
