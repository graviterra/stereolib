# Two diastereomers with the same R/S descriptor at every carbon

Place one chlorine and one hydrogen on each carbon of cyclooctane. Number the carbons from 0 to 7 in ring order and draw the chlorine atoms on two faces of the ring. In one drawing put just chlorines 4 and 7 on the upper face. In a second drawing put chlorines 1, 2, 5 and 6 there. Both structures have the same eight descriptors, **R R S S R R S S**, in that very numbering. The first structure divides the chlorines between its faces six to two. The second divides them four to four. No rotation, reversal of numbering or spatial reflection changes that unordered split. The structures are diastereomers.

This example answers an inverse question. Given the cyclic constitution and the final tetrahedral descriptor at every indexed atom, can one recover the local configurations? Already in a uniformly substituted eight-carbon ring the answer is no. All eight assignments here use Sequence Rule 4b. There are no missing sites or lowercase descriptors. Repeating the two face patterns gives such a pair at every ring size divisible by eight. A second construction gives exponentially many pairwise diastereomers with one fixed, fully uppercase descriptor word. At 240 ring carbons it gives 108 distinct configurations with the same descriptor at each indexed atom.

## Prior observation and scope

John Mayfield, Daniel Lowe and Roger Sayle already illustrated a matched eight-letter collision for two octamethylcyclooctanes in [slide 27 of their ACS Fall 2017 presentation](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27). Both drawings have four methyl groups on each face. In clockwise order from the upper-left carbon their descriptors are `RSRRSRSS`; the molecular replay reproduces both diagrams. This directly anticipates the octagonal ambiguity and the insufficiency of face populations alone. Our contributions here are the explicit derivation for uniformly chlorinated rings, the minimum within that series, and the families with provable multiplicities. The [companion analysis](chirality-from-ring-descriptors.md) counts both achiral configurations and enantiomer pairs within a single descriptor assignment.

## What is counted

Use a binary word $h$ to specify the local tetrahedral hands in cyclic order. A one means clockwise in the frame (previous carbon, next carbon, Cl, H). In a consistently oriented ring drawing the two bits correspond to the two chlorine faces. “Face” records relative configuration in this drawing and places no planarity requirement on a conformation.

Every automorphism of the constitutional graph acts on the carbon cycle by a rotation or a reversal. The attached H and Cl are distinguishable and have no independent permutations. A rotation transports the hands unchanged. A reversal swaps the two carbon positions in every local frame and therefore complements every bit as it reverses their order. Thus the complete orbit of a configuration consists of the words $h_{a+j}$ and $1-h_{a-j}$ for all choices of $a$, with indices read modulo $n$. Taking the mirror image without relabelling complements every bit. In particular, unordered face populations distinguish structures even after allowing a mirror image.

A descriptor word transforms differently. An intrinsic R remains R under an atom relabelling, including one that reverses the traversal. Descriptor words may therefore be rotated or reversed without complementing letters. Keeping these two actions separate is essential to the enumeration. The opening example needs neither action to establish agreement of the outputs.

## A calculation on bits

The [derivation for substituted rings](halocycloalkane-priority.md) specializes particularly simply when every ring site bears chlorine. The relevant procedure for a chlorinated ring is illustrated in [IUPAC Blue Book P-92.5.2.2, Example 3](https://iupac.qmul.ac.uk/BlueBook/P9.html#92522). From focus $i$, unroll the two directions around the ring. Each arm has $n-1$ real CHCl occurrences before it ends at a duplicate of the focus. When viewed from any real occurrence in this same digraph, the inward carbon route outranks the outward one, which encounters its terminal duplicate sooner. With Cl first and H last the auxiliary on the positive arm at depth $d$ is R exactly when $h_{i+d}=1$. On the negative arm it is R exactly when $h_{i-d}=0$. Hence all auxiliary occurrences are uppercase. Constitution, duplicate-node comparisons, isotope, and the categories of stereogenic units cannot distinguish the arms.

Compare each arm's depths $d=2,\ldots,n-1$ with its own reference at depth 1. Define $L_+(d)=[h_{i+d}=h_{i+1}]$ and $L_-(d)=[h_{i-d}=h_{i-1}]$. These indicate like descriptor pairs because complementing all letters on one arm preserves equality. At the first differing pair of indicators, set $p=L_+(d)$, so $p=1$ means the positive arm wins. The focus is R if $h_i\mathbin{\oplus}p=1$, and S otherwise. If there is no such difference, opposite references give a Rule 5 decision (lowercase), while identical references give equivalent arms and no descriptor. These last cases are included in the enumeration.

Here is the entire Rule 4b calculation for the eight-carbon pair. Digits in each column run from site 0 on the left to site 7 on the right.

| Local hands $h$ | First deciding depth at each site | Winning directions $p$ | Final letters |
|---|---|---|---|
| `00001001` | `22223333` | `11000101` | `RRSSRRSS` |
| `01100110` | `22222222` | `10101010` | `RRSSRRSS` |

For example, at site 1 the first word has hand 0. Its two-step positive comparison is like and the negative comparison unlike, so the positive arm wins and gives R. The second word has hand 1. The positive comparison is unlike and the negative comparison like, so the negative arm wins and again gives R. The changed ring priority offsets the change in local hand.

## The smallest ring in this series

Enumerate all $2^n$ local words, retain one representative under rotations and complemented reversals, evaluate the cyclic descriptor word, and group it with all rotations and reversals. Keeping R, S, r, s and absence distinct gives the following exact counts.

| Ring carbons | Configuration orbits | Distinct descriptor words up to ring relabelling |
|---:|---:|---:|
| 3 | 2 | 2 |
| 4 | 4 | 4 |
| 5 | 4 | 4 |
| 6 | 9 | 9 |
| 7 | 10 | 10 |
| 8 | 22 | 18 |
| 9 | 30 | 27 |
| 10 | 62 | 47 |

Eight is the first failure of recovery **within this series**. At eight carbons, 15 descriptor words each represent one configuration orbit, two words each represent two orbits, and one word represents three. The three-orbit case has ordinary uppercase letters throughout. Representatives `00001111`, `00010111` and `00011101` all have four chlorines on each face and share the cyclic descriptor word `SRSRRSRS` up to rotation or reversal. Thus adding the face populations to the descriptors is also insufficient.

## Arbitrarily large pairs

Let $h^k$ denote the concatenation of $k$ copies of a length-$n$ face word. Suppose every site of $h$ has a Rule 4b decision. For any focus in $h^k$, the like/unlike indicators through depth $n-1$ coincide with those at its residue modulo $n$ in $h$. All decisions in $h$ occur in this prefix. The larger ring has the same winning direction and the same local hand at each corresponding focus. Its final descriptor word is exactly the $k$-fold repetition of the original output.

Applying this lemma to the aligned eight-carbon witnesses gives the indexed descriptor word `RRSSRRSS` repeated $k$ times. The unordered face populations are $\{2k,6k\}$ and $\{4k,4k\}$, respectively. They distinguish diastereomers for every $k\geq1$. The construction concerns stereochemical graphs. It asserts neither isolation nor stability of every large ring.

## Exponentially many diastereomers with one indexed descriptor word

Choose either of the following 24-site face patterns independently at each of $m$ consecutive positions around a ring. The letters A and B serve only to identify these blocks.

| Block | Local hands | Chlorines on face 1 |
|---|---|---:|
| A | `010000101110001001000010` | 8 |
| B | `111101101110001001000010` | 12 |

**Theorem.** Every one of the $2^m$ numbered configurations produces the same indexed descriptor word $W^m$, where $W=$ `SSRRSSRRSRSSRSRRSSRRSSRR`. Among these configurations the exact number of distinct stereochemical graphs is the binary necklace count
$$
N(m)=\frac1m\sum_{d\mid m}\varphi(d)2^{m/d}.
$$
Any two distinct graphs in this set are diastereomers. This count is a lower bound on the number of configurations of the entire constitution that produce $W^m$. The construction need not exhaust that set.

**Local check.** Each site in every two-block ring is decided by Rule 4b at depth 2 or 3. The table gives the first deciding depths for both blocks under the numbering used above. Computing $h_i\mathbin{\oplus}L_+(d)$ at those depths gives $WW$ in every row.

| Cyclic input | Depths in first block | Depths in second block |
|---|---|---|
| AA | `332222222333323333222233` | `332222222333323333222233` |
| AB | `332222222333323333222222` | `222233332333323333222233` |
| BA | `222233332333323333222233` | `332222222333323333222222` |
| BB | `222233332333323333222222` | `222233332333323333222222` |

A decision by depth 3 depends only on the seven bits at offsets $-3$ through $+3$ from the focus. An interval of length seven can meet at most one boundary between length-24 blocks. Its pattern, with the same offset inside its central block, occurs in one of the four rows. Consequently the same first decision and output hold in an arbitrary circular concatenation, including a single block repeated around its own closure. This proves the common descriptor word with a local certificate independent of $m$.

**How the blocks were found.** Make a directed graph whose 64 vertices are six-bit suffixes. Appending a bit gives a seven-bit window. Retain the edge only if its central site decides by depth three, and label the edge with that site’s R or S. Search pairs of walks starting at the same vertex that take different edges, emit the same letters at each step, and return to the initial vertex. Two such walks from suffix `000010` yielded A and B. The emitted letter belongs three sites behind the appended bit. The table above uses the sites’ actual indices. This graph was used for discovery. The window tests and counting argument suffice to verify the theorem independently.

**Counting and mirror images.** None of the 23 nontrivial shifts of $W$ fixes it. Thus rotations of the $24m$ atoms preserving $W^m$ must be whole-block shifts. A reversal of the stereochemical graph complements the face bits as it reverses their order. Every word containing A has fewer than $12m$ ones and would acquire more than $12m$ ones under that operation. No word in the family has this many. The only remaining word, $B^m$, has no other balanced word with which to be identified. Therefore two constructed words represent the same configuration exactly when their A/B words are related by rotation.

For a rotation through $j$ blocks a fixed A/B word is determined by $\gcd(j,m)$ freely chosen bits. Averaging $2^{\gcd(j,m)}$ over the $m$ rotations gives the displayed formula by grouping equal greatest common divisors. In particular $N(m)\geq 2^m/m$. At $m=10$, the numerator in the divisor sum is $1024+32+16+8=1080$.

Mirroring a tetrahedral configuration complements every hand. This operation preserves the like/unlike indicators, so it flips every uppercase focus descriptor here. The R/S complement of $W$ occurs in neither $WW$ nor the doubled reversal of $W$ as a length-24 substring. This finite test rules out every cyclic alignment of the mirrored output, in both directions. It also rules out an alignment for any power $W^m$, since every such alignment reduces modulo 24. No two distinct rotation classes in this construction are related by reflection in space.

## Interpretation and reproduction

This is a collision of final, atom-indexed CIP assignments on a stated constitution. It does not establish a collision of complete preferred names, chemical registry identifiers or connection tables retaining local tetrahedral parities. Among the relevant distinctions, [Blue Book P-93.5.1](https://iupac.qmul.ac.uk/BlueBook/P9.html#9351) treats both CIP descriptors and relative ring configurations. Its [P-93.5.1.3.1](https://iupac.qmul.ac.uk/BlueBook/P9.html#935131) also describes the reference-ligand r/c/t notation, which records relative ring configuration and can distinguish different face arrangements. The [IUPAC recommendations on stereochemical drawing, ST-0.6](https://iupac.qmul.ac.uk/drawing/stereo.html) advise retaining stereochemical bonds when descriptors are printed on a drawing. Neither reference is presented as reporting these octagon configurations.

The [collision replay](../../validation/ring-chronology/check_complete_ring_descriptor_collisions.py) independently reads RDKit CIP labels for the numbered eight-carbon pair, checks the small-ring census through ten, and verifies the seven-bit comparisons in every three-block context. The Standard InChIKeys returned for the opening pair are `YVFMUPCGGZJBDB-SCEOJGHWSA-N` and `YVFMUPCGGZJBDB-NQZOXMSESA-N`, respectively. Their distinct stereochemical layers provide a separate check on the input structures.

The [ring assignment calculator](../../tools/halocycloalkane_priority.py) takes a list of chlorine atomic numbers (17 at each site) and the clockwise hand at each site. For independent context, the [earlier molecular replay](../../validation/ring-chronology/check_halocycloalkane_priority.py) checks ring assignments including the Blue Book hexachlorocyclohexane drawings. The finite counts above are exhaustive for the explicit domain and orbit convention given here. The infinite extension follows from the prefix argument.

**Independent molecular checks.** [Five explicit-H coordinate files](ring-descriptor-collisions/structures) encode the two octagons, each 24-site block, and a mixed 48-site ring. Jmol 14.29.17 and RDKit 2025.09.6 read those coordinates and agreed at every carbon. These drawings encode local parity and do not model equilibrium geometries. The [reproduction guide](ring-descriptor-collisions/README.md) gives the versioned commands. Astra agents helped write the paper and audited the orbit count, molecular controls and checker. Fable challenged the possible dependence of distant auxiliary assignments on ring closure. The inward-priority lemma above is necessary for the seven-bit argument.

A separate name-to-structure control passed the literal locanted octachlorocyclooctane string to OPSIN 2.10.0. It declined the assignment at locant 1 and returned no molecule. This refusal provides no independent assignment and no evidence that two published preferred names coincide. The two stereostructures and their indexed outputs are the evidence for the inverse problem.

**Numbering of the opening pair.** Both six-to-two and four-to-four configurations in the opening example are individually achiral. In the drawing numbering, the reflection $i\mapsto3-i$ modulo eight preserves either face word and identifies each configuration with its mirror after the parity change of the reversed traversal. Chlorine locants and constitutional numbering criteria are tied around the entire ring. Minimizing the locants carrying R under [Blue Book P-14.4(j)](https://iupac.qmul.ac.uk/BlueBook/P1.html#144) gives 1,2,5,6 in both cases. [P-93.5.1.1.2](https://iupac.qmul.ac.uk/BlueBook/P9.html#935112) expressly covers achiral cyclic configurations. Applying those provisions yields the common candidate string **(1R,2R,3S,4S,5R,6R,7S,8S)-1,2,3,4,5,6,7,8-octachlorocyclooctane**. This application of the rules has not been independently designated a preferred name for both compounds.
