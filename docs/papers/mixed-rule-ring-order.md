# An exact arm order when one ring contains both alkene and tetrahedral stereochemistry

One substituted carbon ring realizes all binary priorities of length p + 2h. At its focus the first p comparisons read remote alkene geometries. The next 2h − 1 compare the hands of nearer donor carbons with the first hand on their own side. The last comparison reads that first hand absolutely. This gives an explicit order on the arm specifications and identifies the CIP rule that decides every pair.

## Molecule and order

Give the focus Q the neighbours F, Cl and the first carbons of two constitutionally identical arms. On each arm, starting at Q, place h ≥ 1 copies of –CH(F)–CH(Br)–CH₂–, then n ≥ 0 extra methylenes, then p ≥ 1 units –CH=CH– with one methylene between successive units. Attach the two far alkene ends to a **single common methylene** to complete the ring. Use natural isotopic composition and specify both arms' alkene geometries and tetrahedral donor hands. The comparison holds for either indexed tetrahedral hand at Q. These are configurations of a connection table.

Read each arm outward from Q. Let g₁,…,gₚ be its alkene bits (Z = 1, E = 0) and d₁,…,d₂ₕ its donor letters (R = 1, S = 0). Form the binary word

    g₁ … gₚ   [d₂ = d₁] … [d₂ₕ = d₁]   d₁ .

**The arm with the larger word in lexicographic order is senior.** Equality gives identical configured arms and no focus descriptor. A first difference among geometry bits decides by Rule 3. A first difference among equality bits decides by Rule 4b. A difference confined to the last bit decides by Rule 5, giving lowercase r/s at Q. Rules 3 and 4b give uppercase R/S. The transformation is bijective: its last bit supplies the reference hand, and each equality bit then recovers its donor letter. Thus the order has exactly 2^(p+2h) distinct positions, all attained by indexed assignments.

## Why the same donor letters work on the return path

Reflection of the unconfigured ring at Q exchanges the arms and preserves all bond orders, masses and duplicate origins. Rules 1 and 2 therefore tie. Each opened arm has one continuing ring path; terminal atoms and multiple-bond copies attached to it carry no independent stereochemical hand. The two full paths around the ring encounter every physical stereogenic unit once in each direction.

* At each CH(F), fluorine is first and hydrogen last. The CH(Br) neighbour has the forward row (Br,C,H) and outranks the carbon toward Q. That carbon is either Q with (Cl,F,C), a terminal duplicate of Q on the return path, or a methylene with (C,H,H). This gives F, CH(Br), inward carbon, H in both occurrences.
* At each CH(Br), bromine is first and hydrogen last. Its CH(F) neighbour gives (F,C,H), ahead of the outgoing methylene's (C,H,H). The mandatory methylene in each block supplies that neighbour even when n = 0. This gives Br, CH(F), methylene, H in both occurrences.
* At each alkene end the exterior ring carbon outranks hydrogen by atomic number. Reversing the path interchanges the ends and retains the same two senior exterior carriers. Its auxiliary Z/E reading therefore agrees with its physical ring geometry at both occurrences.

Consequently the indexed absolute donor letters equal the auxiliary letters wherever those donors occur. For a fixed atom-order convention, list neighbours at each donor as (carbon toward Q along its original arm, carbon away from Q, halogen, H). The two donor rankings have opposite permutation parities in this common frame. Identical frame-hand bits at successive F and Br donors produce opposite letters.

On the left opened path, the alkene sequence consists of the left geometry word followed by the reversed right geometry word. The right path exchanges left and right. If the near geometry words differ at position i, Z takes precedence over E in sphere 3h + n + 1 + 3(i − 1) from Q. Earlier donor hands cannot break a tie under Rule 3. Equal near words give equal return sequences as well.

When Rule 3 ties, every corresponding donor has the same uppercase stereogenic-unit kind, so Rule 4a ties. The first donor on each arm supplies its own Rule 4b reference. Each later R/S donor contributes a like or unlike comparison to that reference. Here the alkenes carry ordinary Z/E geometry and contribute no R/S-type pair. A near equality-bit difference therefore decides by the first like pair, at the physical depth of that donor. For donor j this is 3 floor((j−1)/2) + 1 + ((j−1) mod 2).

If all near equality bits agree, the two near donor words L and R are identical or bitwise complements. The complete donor streams are L followed by reverse(R), and R followed by reverse(L). These too are identical or complements, respectively; relative to their own first letters the entire like/unlike streams agree. The later traversal has thus been accounted for even when every near comparison ties. There are no lowercase donor descriptors to distinguish by Rule 4c. For complementary near words, Rule 5 prefers the first R donor over S and gives a pseudoasymmetric focus. Identical near words with equal geometries admit an arm exchange preserving the specified donor configurations and alkene geometries. The focus then has two equivalent ligands.

The use of global rule order follows the Blue Book. Its Rule 3 examples include a diene alcohol, and Rule 4b specifies precedence by like over unlike descriptor pairs. The examples here use ordinary E/Z alkenes and constitutionally ranked tetrahedral donors at every occurrence. [IUPAC Blue Book, P-92](https://iupac.qmul.ac.uk/BlueBook/P9.html#92)

## Counts for every length

Put G = 2ᵖ and D = 2^(2h). Count **ordered pairs of indexed arm assignments**, for one fixed mapped hand at Q. Each side has G·D choices.

| First deciding rule | Ordered assignments | Reason |
|---|---:|---|
| Rule 3 | G(G − 1) D² | Distinct geometry words; either donor word is free |
| Rule 4b | G D(D − 2) | Same geometry; the second donor word differs from the first and its complement |
| Rule 5 | G D | Same geometry and complementary donor words |
| Tie | G D | Same geometry and identical donor words |

Each strict row splits equally between left and right winners by interchange. More precisely, the count first deciding at geometry position i is G² D² / 2ⁱ. The count first deciding at donor j ≥ 2 by Rule 4b is G D² / 2^(j−1). The two remaining cases have equal counts. For h = p = 1 this recovers 32 Rule 3, 16 Rule 4b, eight Rule 5 and eight ties among 64 ordered assignments. The spacer count n changes the first distinguishing geometry sphere while preserving all these counts.

## One remote geometry change reverses an absolute descriptor

Take identical all-E geometry words, all-R donors on the left, and R,S,R,… on the right. Rule 4b selects the left arm at its second donor, two bonds from Q. Change just the **last alkene of the right arm** from E to Z. The right arm now wins by Rule 3 in sphere 3h + n + 3p − 2. All donor configurations and the mapped focus hand are retained. The focus letter reverses from uppercase R to S or from S to R, depending on that focus hand. Choosing n arbitrarily large postpones the winning comparison without moving the second donor.

More generally, fix any common geometry word ending in E and make that same single right-hand change. The right arm now wins for **all D² = 2^(4h)** assignments of the donor hands. Before the change there were D ties, D(D − 2) Rule 4b decisions and D Rule 5 decisions. It therefore reverses D(D − 1)/2 previously strict arm orders. Of these, D(D − 2)/2 are uppercase-to-opposite-uppercase changes; D/2 start at a lowercase Rule 5 descriptor and finish with the opposite priority order under Rule 3. Even where the winner is retained, a preceding Rule 5 decision changes to an uppercase reading. These counts concern one specified geometry edit repeated on different input assignments.

## How many focus readings recover the donor hands?

Suppose the hands of all 4h indexed donors are unknown. The carrier identities and the local frame of Q are known. Each query reads just the uppercase letter, lowercase letter or absence of a descriptor at Q in a specified variant. Thus the case of the letter distinguishes a Rule 5 outcome, and the known frame converts each letter to a winning arm. The permitted interventions specify alkene geometries and invert any chosen subset of the right-hand donors at their fixed identities relative to the starting configuration. They describe comparisons on configured structures, without a premise that selective inversion or a measurement at Q can be carried out experimentally.

**Alkene changes alone distinguish exactly five classes.** If the two prescribed geometry words differ, the outcome at Q follows from those words alone. If they agree, their common value drops out of the donor comparison. Thus even access to every alkene assignment supplies just the outcome of one equal-geometry comparison. The two uppercase outcomes have D(D − 2)/2 indexed donor assignments each, the two lowercase outcomes have D/2 each, and the tie has D. All five are populated for h ≥ 1.

**Donor inversions give exact reconstruction.** Write t = 2h and s = t − 1. Denote the two s-bit likeness words by A and B, and the first R indicators by l and r. An inversion of a donor exchanges its own R/S letter in both occurrences because its ligand priorities are constitutional. For any s-bit q and bit e, invert the first right donor if e = 1 and invert its donor j + 1 if qⱼ XOR e = 1. This changes its encoded arm from (B,r) to (B XOR q,r XOR e), leaving the left arm fixed. The query therefore compares two known transforms of the unknown original assignments. Henceforth prescribe equal alkene geometries.

Put δ = A XOR B. If q differs from δ, Q has an uppercase descriptor. At the first set bit j of δ XOR q in donor order, the left arm wins precisely when Aⱼ = 1. This outcome is independent of l, r and e. If q = δ, the likeness words coincide: equality l = r XOR e gives a tie, and inequality gives a lowercase descriptor identifying l by the winning arm.

Query each q once with e = 0. Exactly one q gives a tie or lowercase outcome, identifying δ. For every j, the query at δ XOR unitⱼ differed in coordinate j alone. Its winner recovers Aⱼ; then B = A XOR δ. A lowercase reading at δ gives l and r directly, since they differ. A tie gives l = r, and the additional query (δ,1) distinguishes their two common values. The donor letters themselves follow from the likeness bits and first letters. Direct enumeration checked this decoder for all 16, 256 and 4,096 indexed donor assignments at t = 2, 4 and 6.

| Choice of queries | Exact worst-case focus readings |
|---|---:|
| All interventions chosen in advance | 2ᵗ |
| Later interventions may depend on earlier readings | 2^(t−1) + 1 |

For fixed queries both e values are necessary at **every** q. If only one e is used at q, consider assignments with δ = q and r = l XOR e. The two choices of l give the same tie there and identical uppercase outcomes for all other q when A is kept fixed. If q is never used, the two choices likewise remain unresolved. Unequal-geometry queries supply no donor information. Conversely the complete set of both e values at every q includes every reading needed by the decoder.

For the adaptive lower bound, take A to be all ones and leave δ undetermined. With δ different from every mask queried so far, all equal-geometry replies are uppercase left wins, irrespective of e. Until a final unqueried mask remains, several δ values are consistent with this history. For the final remaining δ, even knowing its value in advance of querying it would leave both first hands unknown. The first time that mask is queried, choose l and r so the result is a tie for the requested e. Both choices of l still fit all replies. Thus at least 2ˢ distinct masks and one further reading are necessary in the worst case, attaining the adaptive bound above. The number of queries grows exponentially in the number of donor pairs for both protocols; permitting adaptive choices reduces the worst-case count by a factor approaching two.

### How much does the letter case contribute?

Keep the known Q frame and distinguish a tie, but retain just the winning arm for each strict reading. This merges the uppercase and lowercase outcomes of each direction. With equal alkene geometries the comparison is now ordinary lexicographic order on two t-bit integers: X = (A,l) and Y = (B,r). The same physical interventions independently realize every t-bit XOR mask m on Y. A query compares X with Y XOR m; it ties exactly at δ = X XOR Y. If it misses, let j be the highest set bit of m XOR δ, numbering the least significant bit zero. The left arm wins precisely when Xⱼ = 1. A known unequal-geometry intervention continues to give no donor information.

**Queries chosen in advance still require all N = 2ᵗ masks.** For any omitted mask m, take δ = m XOR 1. Change the least significant bit of both X and Y. This preserves the tie mask δ. The unique comparison whose highest differing bit is zero occurs at m, so the two assignments agree on every retained reading. With all masks present, the tie determines δ and the signs at δ XOR 2ʲ determine the bits of X, hence also Y.

**Adaptive queries require exactly N − 1 readings for t ≥ 2.** For the lower bound take X to be all ones. Until the tie occurs, every queried mask gives a left win. With two masks unqueried, either can be δ, giving two different Y values with the same history.

For the upper bound, choose an ordering of all masks whose last two differ in a bit other than the least significant bit (for example finish with 0 and 2). Query in this order until the tie occurs or N − 1 distinct masks have been read. If no tie occurred, δ is the sole omitted mask. If it did occur, finish with exactly one mask omitted, chosen among the remaining masks to be different from δ XOR 1. With at least two remaining masks such a choice always exists. If the tie occurred on query N − 1, the condition on the last two masks makes the sole remaining mask a valid omission.

In either case δ is known. For every j, the masks whose highest differing bit from δ is j form the set of integers δ XOR u with 2ʲ ≤ u < 2ʲ⁺¹. This set has 2ʲ members and all their signs reveal Xⱼ. At most one mask was omitted. For j ≥ 1 at least one member remains. The singleton for j = 0 is δ XOR 1, which was retained, including when the omitted mask was δ itself. The readings thus determine all of X and Y. Exhaustive integer checks recovered all ordered key pairs for t = 2 through 6 using respectively 3, 7, 15, 31 and 63 readings; the even widths are realized by the donor blocks above.

For four donors per arm, retaining the case of the Q letter reduces the adaptive worst case from **15 readings to 9**. In general it saves 2^(t−1) − 2 readings, while both fixed panels require 2ᵗ. The gain comes from recognizing the first likeness-word match even when the reference hands differ and the focus therefore has a lowercase descriptor.

## Molecular implementation and replay

The public reader also handles irregularly spaced donors on carbon monocycles. It first uses the constitutional, duplicate-origin, isotope and alkene comparisons already implemented. For the additional donor comparison it requires ordinary isotopic composition, terminal H or halogen substituents, isolated CH=CH units with known geometry, reflected arm constitutions and alkene geometries, and specified hands at the other saturated carbons with unequal side atoms.

At a donor, the two ring neighbours are both carbon. After the cut, exactly one carbon on each side can continue at any depth. Compare the sorted atomic numbers of its three children. At CH=CH one child is a terminal carbon copy of the opposite alkene atom. Matching rows leave only the two continuing paths to compare in the next sphere. A terminal duplicate of the focus has no real children. An occurrence at signed position d ≠ 0 on the opened backbone is unequally far from its two terminal duplicates, so this constitutional comparison terminates. Using its result in the actual tetrahedral neighbour order gives each occurrence its own auxiliary hand. The reader scans the complete arm sequences relative to their first donors. On an irregular ring the two occurrences of a donor can have different auxiliary hands. [Molecular reader](../../tools/mixed_ring_priority.py)

The reader and RDKit 2025.09.6 agreed on 896 one-pair presentations and a further 200 assignments covering multiple donors, multiple alkenes, opposite focus hands and changed atom numbering. The public reader also reported the predicted deciding rule and sphere at each strict focus. At h = 9, p = 8, n = 32, the last alkene pair decided in sphere 81, while with geometries matched the last donor could decide in sphere 26. Stock Centres 1.0 independently returned 60 R, 60 S, 20 r, 20 s and 40 unassigned results on the 200 exported inputs. The largest record contained 466 explicit atoms. The Java labeller reads the physical carriers and hands. Its output checks the final letter. [Molecular comparison and inputs](../../validation/ring-chronology/check_mixed_rule_ring_switch.py)

A second panel places donors at additional ring positions, including the carbon directly opposite the focus. The reconstruction replay checks every ordered key pair with both focus hands at t = 2, 4 and 6, then uses 1,088 freshly assigned RDKit records at t = 2 and 4 for both observation protocols. As a separate check, an exhaustive search over adaptive decision trees used only the RDKit label table and physical right-hand inversions. For each candidate set it tries each possible inversion and asks whether every resulting subset can be distinguished with one fewer query. It reproduced the optimal depths of 9 and 15 over all 256 four-donor configurations without supplying the arm-order formula or the proposed protocols. These are calculations on specified structures. The interventions require known donor identities and a fixed mapped hand at the focus. Laboratory preparation and selective inversion of the compounds would require independent evidence. [Occurrence checks](../../validation/ring-chronology/check_mixed_ring_occurrences.py) · [Reconstruction from molecular labels](../../validation/ring-chronology/check_mixed_ring_reconstruction.py)

Marshall and Lewellyn discussed identical bridges in their experimental [10.10]betweenanene work. Their example motivates asking which features survive exchange of the two ring paths. Here the focus is a tetrahedral carbon and a specified change elsewhere on the ring can make the two paths distinguishable even when some nearer comparison favours the other path. [Marshall and Lewellyn, JACS 99 (1977), 3508–3510, footnote 8](https://doi.org/10.1021/ja00452a057)

For a direct SMILES example the following command returns a lowercase s, with Rule 5's reference donor in sphere 1. In the remaining commands use Python 3.11 with assertions enabled, RDKit 2025.09.6, and Java 17. Set CP to the class path of the compiled Centres core at the pinned revision and Guava 13.0. [Centres sources](https://github.com/SiMolecule/centres/tree/aaed608ee1d917fcd5f72964d9ca6227bd790804)

```sh
python3 tools/polycyclic_alkene_priority.py 'F[C@@H]1[C@H](Br)CC/C=C/C/C=C/CC[C@H](Br)[C@H](F)[C@@]1(F)Cl' --atom 17
mkdir -p tmp/classes
python3 validation/ring-chronology/check_mixed_rule_ring_switch.py --export-centres tmp/words.tsv
python3 validation/ring-chronology/check_mixed_ring_occurrences.py
python3 validation/ring-chronology/check_mixed_ring_reconstruction.py
javac --release 17 -cp "$CP" -d tmp/classes validation/ring-chronology/{CentresProbe,MixedRingOrderOracle}.java
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/words.tsv
```
