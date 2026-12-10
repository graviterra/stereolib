# A higher fork separates rooted mirror symmetry from CIP descriptor case

Two questions that agree on the small branched ligands in our earlier study give different answers one level higher. Are two configured daughter trees mirror images? Does CIP ranking assign a lowercase descriptor to the carbon joining them? We found a molecular counterexample to using the answer to the first question to decide the second. It produced an incorrect alkene descriptor in an interim version of TetraStereo. The corrected reader checks the local priority comparison before using that fork's kind elsewhere.

A subsequent study traces the separate branched E/Z disagreement to recursive child ordering and core-bond treatment. It derives an all-size ring threshold insensitive to the latter choice. Branched-reference audit (unpublished)

## The molecular falsifier

A word describes a rooted binary carbon tree with CH(F)Cl terminals and fixed fork frames. A fork's two physical daughter slots are ordered relative to the parent and H. Reflection reverses that order at every fork and inverts each terminal hand. Thus the rooted mirror of a word is its reverse complement. This representation distinguishes physical configurations independently of CIP labels. Tree construction and proof (unpublished)

Take **u = 00011000** and **v = 00100100**. They are distinct. Both contain two ones, whereas the mirror of u contains six. Join u and v as daughters of one fork and u and its mirror as daughters of a second. Place the two forks on the neighbouring carbons of the exocyclic cyclodecane alkene, with external Cl on the left carrier side.

| Structure or change | Left fork | Right fork | Alkene |
| --- | --- | --- | --- |
| Put (u,v) on the left and (u,mirror(u)) on the right | r | r | E |
| Exchange the two test forks | r | r | Z |
| Put identical copies on both sides, with matching carrier frames | Same | Same | Equivalent ring arms |

The composition in the first row is C₉₃H₁₁₈Cl₃₃F₃₃. Both RDKit and stock Centres return the two lowercase letters and E. RDKit’s CIP labeller shares implementation ancestry with Centres. The reference trace and the explicit mirror controls provide additional checks. The stock endpoint trace identifies Rule 4b. A separate trace follows the winning like pair four bonds from the ring endpoint. The archived reader withheld the composed comparison. An interim implementation assigned the left fork ordinary status from the distinct nonmirror daughters and predicted Z by Rule 4a in sphere two. That inference fails on this structure. The result documents how the pinned implementations behave. Comparing it with the full normative CIP procedure requires an independent source interpretation. Hanson and co-workers discuss the use of two reference hands when deciding pseudoasymmetry. Structures and isomeric SMILES (unpublished) · Independent referee derivation (unpublished) · [IUPAC P-92](https://iupac.qmul.ac.uk/BlueBook/P9.html#92) · [Hanson et al. (2018)](https://doi.org/10.1021/acs.jcim.8b00324)

One level down, attaching u and v directly gives a different diagnostic. The two near-ring carbons both carry S, and the two input trees themselves have different, nonmirror configurations. The stock ring comparison nevertheless reaches Rule 5 and assigns seqTrans. Reversing the entered alkene geometry exchanges seqTrans and seqCis. Explicitly mirroring the complete structure also exchanges them. The local priority calculation and the stereochemical relationship between complete molecules answer different questions.

## Removing the ring

Fable raised the possibility that a ring-closure duplicate changed the meaning of the daughter words. We tested that explanation by building an acyclic molecule from scratch. Its central CH is bonded to F and to the two complete trees u and v. Each of the 16 terminal carbons bears H, F and Cl. With every spacer removed, the formula is **C₃₁H₃₁Cl₁₆F₁₇**. The two individually capped daughter molecules and their explicit mirrors give four distinct canonical isomeric SMILES. The same central carbon nevertheless receives **r** from RDKit and stock Centres. Exchanging just the two daughters gives s. Mirroring the complete structure preserves each lowercase descriptor. Acyclic structures and separated daughters (unpublished)

The stock trace gives a short, inspectable reason for the letter. Comparing v against u with an R reference gives the like/unlike sequences `ulululllull` and `uullulllull`. The second entry favours v. With an S reference the sequences are `lulluuuluuu` and `lluluuuluuu`, so the second entry favours u. These opposite signs are the pseudoasymmetric outcome in the pinned Rule 5 implementation. The entered neighbour order is F, u, v, H; the ranked order is F, v, u, H. One transposition gives r. On global reflection the reference signs exchange and the entered parity also inverts, retaining r. This trace has no alkene or ring-closure nodes. Referee report and reproduction (unpublished) · [Stock Rule 5 implementation](https://github.com/SiMolecule/centres/blob/aaed608ee1d917fcd5f72964d9ca6227bd790804/core/src/main/java/com/simolecule/centres/rules/Rule5New.java)

For all 65,536 ordered pairs of eight-terminal inputs on the acyclic scaffold, direct whole-molecule assignment gives 256 unassigned, 144 r, 144 s, 32,496 R and 32,496 S. The 240 distinct mirror-paired inputs all give lowercase. **Exactly 48 additional ordered pairs give lowercase despite being distinct and nonmirror.** Stock Centres checked all 48. With two, four and eight total terminals, exhaustive assignments of all 4, 16 and 256 configurations show no such exception. Sixteen total terminals is the first failing size in this spacer-free, F-capped series.

The exceptions have structure. Relate two inputs when their common central fork is unassigned or lowercase. Checking every neighbourhood gives 16 singleton classes, 108 pairs and six quartets. Every member of each class has the same partners, making this an equivalence relation on these 256 inputs. Each quartet merges two physical mirror orbits. One consists of 00011000, 00100100, 11011011 and 11100111. Whether the relation stays transitive on other families remains open. [Census verifier and quartet extraction](../../validation/ring-chronology/check_acyclic_profile_exceptions.py)

The same assignment persists in an infinite series under the pinned rules. Replace F at the central carbon with OH or a straight-chain alkoxy group of any length. At an internal fork of depth d = 1, 2 or 3, the inward side first reaches O at distance d + 1, while an outward side first reaches terminal halogens at 5 − d. Inward sister halogens are at least 7 − d bonds away. At equal distance the outward rows contain Cl and the inward rows contain none. Thus all relevant inward/outward constitutional comparisons finish before atoms beyond O matter. The reference lists in the two downward trees and the central parity are preserved. Across both orientations and whole-structure mirrors, stock Centres and RDKit agreed on 32 oxygen-capped controls through a 128-carbon chain, in addition to 128 fluorinated controls. Homolog proof and reference-string audit (unpublished)

## How much of the comparison survives at arbitrary depth?

Record at each fork the relation between its two daughter words and retain the unordered pair of daughter profiles. This gives an exact structural enumeration. If a profile has n configurations and a of them are self-mirror, there are n equal ordered pairs, n − a distinct mirror pairs and n² − 2n + a other pairs of configurations in that same profile. Two different profiles with n and m configurations produce 2nm ordered pairs. This recurrence describes configured trees at every height. The nested witness above prevents identifying every resulting class with a CIP kind.

A quantitative chemical bound survives. Keep just the bottom four-terminal blocks, which have five certified profiles of sizes 8, 2, 2, 2 and 2. Preserve which branches meet above them and erase the kinds of all higher forks. If the full Rule 4a comparison ties, these projected trees must still match. At each higher fork the two child profiles are unordered, so a match requires one of two pairings. For independent uniformly chosen terminal words, doubling the number of leaves raises the tie probability to at most twice the square of its previous bound. For m ≥ 4 terminals per arm, the resulting bound is ½(5/8)^(m/4). Computing the unordered-pair probabilities directly gives a stronger bound.

| Terminals per input | Distinct projected profiles | Upper bound on probability of a Rule 4a tie |
| ---: | ---: | ---: |
| 4 | 5 | 0.3125 |
| 8 | 15 | 0.131836 |
| 16 | 120 | 0.029873 |
| 32 | 7,260 | 0.001703 |
| 64 | 26,357,430 | 0.000005748 |

Even so, a single actual Rule 4a profile can contain at least 2^(m/2 − 1) configurations. The construction repeatedly joins pairs of three distinguishable profiles. Each join has daughters already distinguished by Rule 4a, so the new fork is ordinary and both daughter orders are possible. The probability bound and the construction use the specified rooted tree, spacers and ring host. They give neither chemical abundances nor a frequency estimate for arbitrary compounds. Proofs (unpublished) · [Exact counts and exhaustive small-tree enumeration](../../validation/ring-chronology/check_fork_profile_counts.py)

## Complete ring comparison for eight terminals per arm

There are 256 possible inputs on each side of the unmarked ring reporter. The public reader and stock endpoint trace agree on all 6,944 within-profile cases. Rule 4b decides 6,232, Rule 4c decides 432 and Rule 5 decides 24. The remaining 256 are exact ties, one for each input paired with itself. The 21 profile representatives form a strict Rule 4a order in all 420 directed comparisons. Replacing both representatives with other members preserved the order in a further 420 tests.

These results determine the table. We independently built and labelled **each of the 65,536 molecules** with RDKit. The resulting file was byte-for-byte identical to the lookup. There are **32,628 E, 32,628 Z, 12 seqCis, 12 seqTrans and 256 unassigned**. Stock directly verified 7,784 distinct molecular inputs. On the 48 pairs highlighted by the acyclic census, this ring gives twelve of each assigned bond descriptor. This is full coverage for the specified eight-terminal inputs on this ring and carrier geometry. [Lookup construction](../../validation/ring-chronology/check_height_three_fork_order.py) · [Independent whole-molecule replay](../../validation/ring-chronology/check_eight_leaf_oracle.py)

## Testing the mirror relationship with an alkene

In the first design the test forks occupy sphere two. A second pair of marked carbons in sphere three favours the right arm when the two test trees agree. Against the reference (u,u), a nonstereogenic versus assigned fork distinguishes equality in the checked cases. Against (u,mirror(u)), this same design agrees with the expected mirror-equivalence test on all 256 four-terminal pairs. The eight-terminal counterexample gives **E for a nonmember**. A larger passing panel alone would not explain this error.

A second design makes two separate comparisons, against u and against its mirror. Each comparison is embedded in another fork, where an assigned inner unit of either kind competes with an identical-daughter control. Any positive inner assignment therefore gives an ordinary outer fork. There are two corresponding fixed ordinary controls on the opposite ring arm. At the ring alkene, an absent outer fork on the test side gives E. When both outer forks are ordinary, the later marker gives Z. This corrects the counterexample. The general statement requires that each unequal input pair give an assigned inner unit in the relevant occurrence. The new study retains that hypothesis explicitly. [Construction and physical tests](../../validation/ring-chronology/check_normalized_fork_flags.py)

Lean verifies the two-stage comparison on ordered trees and proves that exact-reference contexts distinguish all different model trees. Its three-way input is the structural daughter relation. The counterexample prevents treating this theorem as an unconditional proof of the molecular mirror-orbit test. [Lean theorem](../../TetraStereo/Combinatorics/ForkClassReadout.lean)

## Validation boundary

The corrected public reader assigns the previously withheld E case and all 140 arbitrary-frame inputs from the original seeded sample. A separate branched control gives E in stock Centres and Z in RDKit. The reader withholds that assignment. The audit records the physical hand settings and both programs' results. This discrepancy remains unresolved. [Branched controls](../../validation/ring-chronology/check_branched_priority_invariance.py)

The generator below reproduces both complete tables. Each row gives the two eight-bit inputs and the descriptor. A dash denotes absence; the ring table uses e for seqTrans and z for seqCis.

## What changes when the same tetrahedral input is presented twice?

A separate replay replaces the exocyclic double bond with a tetrahedral carbon. Each of 96 configured inputs has four presentations, obtained by reversing the atom numbering, the order of tetrahedral records, or both. The molecular graph and the physical local hands are carried through each change. For 22 inputs, pinned Centres 1.0 gives both R and S across the four presentations. In one four-membered ring with methyl and H at the focus (`original.4.Me-H.0.1`), reversing just the record order changes its answer from S to R. The project reader gives S throughout that example and RDKit 2025.09.6 gives R throughout. The experiment establishes sensitivity to presentation in Centres. It leaves the chemical assignment of the disputed example open. [All 384 readings](data/branched-fork-transport/readings.tsv) · [Structures, permutations and replay](../../validation/ring-chronology/check_tetrahedral_fork_transport.py)

The extended replay adds spacer and ring-exchange controls. It checks 36 exact ties and records 560 presentations, including the original panel. The extended table also records the sphere of the deciding comparison. [Extended readings](data/branched-fork-transport/extended-readings.tsv)

## Reproduction

Set CP to the compiled stock Centres revision and Guava, as in the preceding study. Use Python with RDKit 2025.09.6 for molecular replays. The profile recurrence uses only the Python standard library. [Stock Centres revision](https://github.com/SiMolecule/centres/tree/aaed608ee1d917fcd5f72964d9ca6227bd790804)

```sh
mkdir -p tmp/classes
python3 validation/ring-chronology/check_fork_profile_counts.py
python3 validation/ring-chronology/check_acyclic_nonmirror_fork.py --export-centres tmp/acyclic.tsv
python3 validation/ring-chronology/check_normalized_fork_flags.py --export-centres tmp/flags.tsv
python3 validation/ring-chronology/check_nested_tree_identity.py --export-centres tmp/marker.tsv
python3 validation/ring-chronology/check_class_profile_ring_forks.py --export-centres tmp/four-leaf.tsv
javac --release 17 -cp "$CP" -d tmp/classes validation/ring-chronology/{CentresProbe,MixedRingOrderOracle}.java
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/flags.tsv
python3 validation/ring-chronology/check_tetrahedral_fork_transport.py tmp/fork-transport --classpath "tmp/classes:$CP"
cmp tmp/fork-transport/readings.tsv docs/papers/data/branched-fork-transport/extended-readings.tsv
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/fork-transport/stock.tsv
```

Rebuild both complete molecular tables and check the exceptional groups with the same generator used for the independent census.

```sh
python3 validation/ring-chronology/check_eight_leaf_oracle.py --workers 4 --output tmp/ring.tsv
python3 validation/ring-chronology/check_eight_leaf_oracle.py --acyclic --workers 4 --output tmp/acyclic.tsv
python3 validation/ring-chronology/check_acyclic_profile_exceptions.py tmp/acyclic.tsv tmp/ring.tsv
```
