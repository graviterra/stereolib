# What one rooted CIP comparison retains about a branched ring

A program that assigns CIP letters to a ring can discard information it has already calculated. For a known constitution in the [saturated C/O/S monocycle class](../heterocycle-ring-recovery.md), choose one active ring carbon and a direction of traversal. Keep the ordered auxiliary letters on that entire arm of the rooted comparison, together with the chosen carbon’s final descriptor. The [one-arm theorem](../one-arm-ring-certificate.md) proves that this record identifies a single molecular configuration.

Every other active carbon occurs once along this arm, with its four occurrence-specific priorities determined by the constitution. Its auxiliary letter therefore gives its hand. If the focus has an uppercase or lowercase descriptor, it determines the last hand. If the descriptor is absent, the two surviving indexed inputs are related by a reflection. This includes the one-active-site case. The empty-hand case requires no reading. At an even number of active sites, the reading recovers every indexed hand uniquely, even before taking molecular symmetry into account. The [decoder](../../../tools/one_arm_ring_certificate.py) accepts the original pendant ordering. Its comparison key respects ring renumbering and preserves the distinction between enantiomers. A program that stops at the first decisive difference might not have materialized all of these letters. The record is additional structural information and has no asserted status as an IUPAC stereodescriptor.

## A historical pair and a large inverse

Mayfield, Lowe and Sayle presented two differently configured octamethylcyclooctanes with the same final letters on [slide 27 of their 2017 ACS presentation](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27). Start at the upper-left carbon and follow the ring clockwise in the published drawing. The two final arrays are both `RSRRSRSS`. The first carbon has descriptor R in both. Its positive arm gives **SSRRRRR** in one and **SRSRRRR** in the other. The methyl-bearing carbon immediately before the return duplicate has an occurrence-specific ranking; the letters in this table were computed on the opened arms.

On the archived 48-carbon ring, all 1,287 configurations giving the same specified final array have **different 47-letter positive arms** at locant 1. Its final descriptor is S throughout. The [47-letter readings for all original IDs](../data/branched-ring-identification/c48-one-arm.tsv) are included. A separate [one-bit comparison at each site](../ring-second-donor-trace.md) also separates all 1,287. The [trace table](../data/branched-ring-identification/c48-traces.tsv) records the result at every numbered site.

For that shorter trace each active site must be fixed by a constitutional reflection and there must be at least five. Record whether Rule 4b first decides at the second active donor, skipping intervening inactive sites. In constitutionally ordered pendant frames its bit at site $i$ is $h_{i-2}+h_{i-1}+h_{i+1}+h_{i+2}$ modulo two. Every attainable trace leaves exactly $2^k$ indexed hand words before examining the ordinary descriptors, where $k=1+[2\mid A]+2[3\mid A]$ for $A$ active sites. Thus at most sixteen indexed possibilities remain at any size. The [decoder](../../../tools/ring_second_donor_trace.py) recovers the candidates. The general one-arm theorem above has no all-sites-on-axes restriction.

## Why constitutional symmetry alone eventually fails

The [simple-substituent criterion](../sparse-ring-inverse.md) used just two features: at least eight active carbons and two distinct constitutional reflections that fix active carbons. These remain necessary for a collision in the broader reader, and are sufficient at eight active carbons. At nine, the [first counterexample](../branched-axis-transfer.md) has nine axes and **30 configurations with 30 different final arrays up to ring numbering**. Each ring carbon carries H and a branched 127-carbon substituent. Two ring numberings can still give the same indexed letters. Each such doublet describes one molecule. This C₁₁₅₂H₂₃₀₄ structure is a finite molecular graph; no physical preparation or stable conformation is claimed.

The branching changes an auxiliary ranking before the midpoint. All 512 indexed hand words were checked using the full project reader and a separate four-distance comparison. RDKit reproduced the critical sign change on two opened-path controls. An intact-cycle RDKit assignment did not finish; a single-site attempt reached a 400-million-iteration limit. The [rank-window proof](../uniform-branch-rank-window.md) explains why two distinct pendant trees repeated around a uniform carbon ring can change the controlling donor parity at most twice before the midpoint. The [finite census](../../../tools/uniform_branch_profile.py) considers all 349 resulting candidate profiles at sizes three through 21. Among sizes eight through 21, only size nine has any injective profile, and both injective profiles there are realized by admitted trees. The census makes no statement about larger sizes.

## When the letters still decide chirality

For an odd number $A\ge3$ of active sites in the admitted class, the molecule is **achiral if and only if at least one active site has a lowercase r or s**. In an achiral state the number of such letters gives the number of ring rotations that preserve the complete decorated configuration. A constitution admitting a reflection has exactly $2^{(A-1)/2}$ achiral molecular classes; one with no reflection has none. The [proof and distribution](../odd-ring-chirality.md) distinguish achirality of the specified configuration from the geometry of an individual conformation. At nine uniformly decorated active sites there are 14 achiral classes with one lowercase letter, one with three and one with nine. Seven enantiomeric pairs give the other 14 configurations.

The [Blue Book](https://iupac.qmul.ac.uk/BlueBook/P9.html) defines lowercase stereodescriptors for pseudoasymmetric units. [Balaban (1978)](https://hrcak.srce.hr/en/file/288908) used Pólya enumeration for substituted cycloalkanes. The result above connects the lowercase letters of an individual odd-site ring to the reflections that identify that molecule with its mirror. It does not classify chirality from lowercase letters in arbitrary molecules.

## Exact decisions when branches are present

The [affine inverse](../ring-affine-inverse.md) counts indexed assignments consistent with any combination of observed uppercase or lowercase letters, observed absences, and unobserved sites. Once the first decisive donor depth has been chosen, the remaining restrictions are linear equations in the hand bits over GF(2). The solver sums their disjoint solution counts. In the 129-active-site ring bearing H and CF₃ at every carbon, observing r at just one active site leaves exactly $2^{64}$ indexed assignments. In the complete 48-site example it independently reproduces 1,287.

The [collision decision procedure](../../../tools/branched_ring_collision_sat.py) instead asks whether **any** pair on a given constitution can share an entire array. It constructs two Boolean versions of the forward comparison, requires equal outputs, and excludes all molecular isomorphisms between the candidates. A SAT model gives two witnesses that are checked against the full forward reader. The general program accepts UNSAT only from the requested solver and distinguishes timeouts or malformed output as UNKNOWN. For the nine-site branched counterexample a [deposited refutation](../data/branched-ring-identification/sat-certificate/manifest.json) can be verified without running the solver. The checker regenerates the exact Boolean formula and verifies all 14,291 clause additions leading to a contradiction. This complements the independent enumeration of 512 inputs. Both general procedures can require exponential time. Neither the proofs nor the reader make claims about fused cycles, multiple bonds, isotopes, independent pendant stereochemistry, or complete preferred names. Fable checked the need to take all compatible numberings into account in molecular counts from partial observations. Astra agents derived and audited the proofs, algorithms and controls.

## Reproduction

Use Python 3.11, RDKit 2025.09.6 and assertions enabled. CaDiCaL is required for the SAT examples. It can be supplied on PATH or from an existing Lean installation; these tests require no Lean build. From the distribution root run:

```sh
python validation/ring-chronology/check_branched_axis_counterexample.py --rdkit
python validation/ring-chronology/check_uniform_branch_profile.py
python validation/ring-chronology/check_odd_ring_chirality.py
python validation/ring-chronology/check_affine_ring_inverse.py --c48
python validation/ring-chronology/check_branched_ring_collision_sat.py
python validation/ring-chronology/check_ring_unsat_proof.py
python validation/ring-chronology/check_ring_second_donor_trace.py --panel docs/papers/data/ring-inverse-revision/data/configurations.tsv --output reconstructed.tsv
cmp reconstructed.tsv docs/papers/data/branched-ring-identification/c48-traces.tsv
python validation/ring-chronology/check_one_arm_ring_certificate.py
```

The 48-site affine count and the explicit deep-branch computations take longer than the small examples. The archive preserves the earlier methyl-spacing results and the original 1,287 hand words.
