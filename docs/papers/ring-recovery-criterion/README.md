# Exactly when do CIP descriptors recover a halogenated ring?

**All-size classification.** At every carbon of one saturated monocycle place H and one of F, Cl, Br or I. Specify the constitution, ring locants and local tetrahedral configurations. Count the distinct reflections of the constitutional ring that both preserve the halogens and fix at least one carbon. The complete indexed CIP array uniquely identifies every configurational stereoisomer **if and only if the ring has fewer than eight sites or the count is at most one**. For every constitution failing this test we give a pair of inequivalent structures with the same full array. Individual arrays on such a constitution can still have unique inverses. Absence of a descriptor is an outcome, distinct from unspecified input geometry.

A reflection means the permutation of locants $i\mapsto a-i$ modulo $n$. Its axis is a symmetry of the labelled connectivity diagram, not a prediction about the point group of an equilibrium conformation. A reflection of an even polygon through two opposing bonds fixes no carbon and is excluded. Sites at an even ring's opposite ends of the *same* axis count only once.

For example, put F at carbon 1 of an eight-carbon ring and Cl at the other seven sites. Only the axis through carbons 1 and 5 survives, so the letters recover every configuration. Now put F at carbon 5 as well. The reflection through carbons 3 and 7 also preserves the pattern. In this second constitution the hand words `01000101` and `11101101` both give **RSRSRSSR**. The two molecules have three and six halogens, respectively, on the face encoded by 1. Their unordered face populations differ. This example shows why adding a second identical substituent at an antipode can restore the ambiguity.

The [sparse-ring extension](../sparse-ring-recovery/README.md) includes methyl, amino, hydroxyl and sulfanyl substituents and arbitrary CH₂ gaps. Only substituted carbons count towards its threshold of eight.

## Proof and computation

1. An active carbon with unequal ring paths receives an uppercase letter by Rule 1a. Knowing that letter determines its hand. If a single reflection fixes all the remaining active sites, there are at most two unknowns. The [axis proof](../primitive-ring-recovery.md) shows how the first differing like/unlike pair or the first opposite reference resolves the unknowns. If only their joint parity is determined, reflection of the whole molecule exchanges the two admissible hand words. This sufficiency proof also applies to branched rings with the nonstereogenic pendant trees in the [carbon](../branched-cycloalkane-stereo.md) and [C/O/S](../heterocycle-ring-recovery.md) readers. An aperiodic constitutional word automatically satisfies the single-axis criterion.
2. If several vertex-fixing reflections survive in the halogen class, the carbons on their axes are equally spaced. For spacing at least two, [two explicit configurations](../primitive-ring-recovery.md#a-converse-for-separated-axes-on-halogenated-rings) give the same descriptors and different unordered axial face populations. Three axial carbons on an odd ring require a separate construction. When the spacing is one, reflection about every vertex forces the halogen word to have period one or two. The [all-size witnesses](../every-size-uniform-collision.md) give a collision in that case for every size from eight. For sizes three through seven, several vertex-fixing axes can occur only at spacing one: three or more separated axial sites on an even cycle come in antipodal pairs, so require at least eight sites, while on an odd cycle both their number and spacing are odd. At spacing one the complete uniform and alternating comparisons reduce to the same local rule for every choice of halogen. Direct enumeration of the two possible symmetry groups proves uniqueness through seven.
3. The [classifier and witness generator](../../../tools/halogen_ring_injectivity.py) finds reflections by matching the colour sequence against the doubled reverse sequence. This takes linear time for the decision. Producing a witness may take longer. The [independent small-ring search](../../../validation/ring-chronology/check_binary_ring_axes.py) tests the remaining cases through twelve carbons for every binary halogen pattern. The [constructive check](../../../validation/ring-chronology/check_halogen_ring_injectivity.py) also reassigns molecular witness pairs with RDKit. These checks supplement the all-size argument.

### Counting which constitutions can be ambiguous

The count is over **indexed substitution patterns** on a fixed ring. Use a palette of $K$ distinct halogens. Let $p$ divide $n$ and let $P(p,a)$ count primitive length-$p$ words invariant under the reflection with offset $a$. On a length-$p$ motif let $f(p,a)$ be the number of solutions to $2i=a$ modulo $p$. The reflection has $(p+f(p,a))/2$ orbits. Subtracting the fixed words of every smaller minimal period gives
$$
P(p,a)=K^{(p+f(p,a))/2}-\sum_{d\mid p,\ d<p}P(d,a).
$$
Only the parity of $a$ enters this formula. No primitive word has two distinct reflection offsets, since their composition is a nontrivial rotation. Repeating a primitive word $n/p$ times lifts the reflection to offsets $a+jp$ for $0\le j<n/p$. For $n\ge8$, sum $P(p,a)$ over $p\mid n$ and $0\le a<p$ exactly when at least two lifted reflections fix a vertex. At an odd size all lifts do. At an even size, just the even offsets do. This counts every susceptible indexed word exactly once, including the constant words.

| Ring carbons | Susceptible patterns, two halogens | Susceptible patterns, four halogens |
|---:|---:|---:|
| 8 | 12 of 256 | 112 of 65,536 |
| 9 | 8 of 512 | 40 of 262,144 |
| 10 | 4 of 1,024 | 16 of 1,048,576 |
| 12 | 48 of 4,096 | 832 of 16,777,216 |
| 48 | 101,112 of $2^{48}$ | 807,288,352 of $4^{48}$ |

At prime sizes of at least eleven, only the $K$ constant words can have a collision. More generally, a susceptible motif has period $p\le n/2$ and a reflection. The counts are bounded above by $n^2K^{n/4+1}$, using the orbit bound above for each proper divisor and offset. Thus for fixed $K>1$ the fraction of susceptible constitutions decreases exponentially, even though the number of configurations with one descriptor sequence can grow exponentially in an exceptional constitution. This concerns a uniform count of patterns, with no assumptions about their prevalence in chemistry.

## One isotope mark recovers the original ring

Assign one chosen ring carbon mass 13 and other carbons mass 12; keep every local tetrahedral frame. Read the **recalculated** complete CIP array for the labelled structure. The [marked decoder](../../../tools/ring_isotope_recovery.py) recovers one marked molecular configuration. Removing the virtual isotope therefore recovers the original unmarked configuration. This does not infer new data from the old CIP array. Choosing an unspecified marker position on two equivalent molecules can give different labelled derivatives; no arbitrary choice of atom is promoted to a canonical identifier.

For the wider saturated C/O/S domain described above, constitutional priorities resolve every auxiliary at a real nonfocus carbon on an unrolled ring arm. Such a carbon encounters the two terminal duplicates at different distances, even though the physical cyclic neighbours could have tied. A real pendant has no duplicate. Thus the isotope cannot change any of the auxiliary rankings decided by Rule 1a. Where a root's two unlabelled ring arms are constitutionally tied their rooted trees match, so Rule 1b is tied as well. If the two routes reach the marked real carbon at unequal distances, the shorter route wins by [Sequence Rule 2](https://iupac.qmul.ac.uk/BlueBook/P9.html#923). All atoms up to that first unequal isotope pair are matched. If the distances agree, or the focus is itself the mark, both isotope patterns coincide and the unlabelled focus decision survives. Every unresolved active focus now lies on the single reflection through the marked carbon. The axis proof applies with the isotope-preserving reflection, so there is at most one molecular inverse. A ring with no ring carbon in this domain has no tetrahedral ring hand to recover. The graph adapter accepts a uniform background of explicit ¹²C or uniformly unspecified other carbons. Mixing those annotations can create an extra Rule 2 comparison and is rejected.

For uniform CHCl rings the decoder takes linear time. Off the axis, invert the uppercase descriptor using the known direction of the shorter route to the mark. Assign the one or two remaining hands in at most four ways and check their original comparisons. For fixed locants the only two-fold indexed answers occur when all off-axis reflected hand pairs are opposite. The two words are related by isotope-preserving reversal. With $f=1$ for odd rings or $f=2$ for even rings, there are $2^{(n+f)/2-1}$ such descriptor arrays. All other attainable indexed arrays have one preimage. Once reversal of numbering is allowed, the number of marked configurations is $2^{n-1}$ because that reversal flips the hand at the mark and fixes no full hand word.

In the two octachlorocyclooctanes with unmarked array RRSSRRSS, labelling carbon 1 gives **RSSSRRRS** and **RRRSRSSR**. In the [48-carbon example](../exact-48-ring-descriptor-inverse.md), one mark at the same locant gives **1,287 distinct labelled arrays** for the 1,287 previously indistinguishable configurations. Each decodes to its original hand word in the chosen numbering. The [before-and-after table](../data/ring-recovery-criterion/data/marked-configurations.tsv) records the hand word and both complete arrays for each saved structure ID. RDKit 2025.09.6 independently assigned all 61,776 labelled sites. These are computed isotopologues; no synthesis or spectroscopic readout is asserted.

## Sugar control and limits

The [heterocycle proof and replay](../heterocycle-ring-recovery.md) cover all 32 assignments of the unmodified aldohexopyranose constitution and all 32 of its methyl glycoside. Each gives distinct letters for all 32 configurations in its own series, with no isotope needed. C1 through C5 are indexed in carbohydrate numbering. [α-D-Glucopyranose](https://pubchem.ncbi.nlm.nih.gov/compound/79025) gives SRSSR and its C2 epimer [α-D-mannopyranose](https://pubchem.ncbi.nlm.nih.gov/compound/185698) gives SSSSR. This control does not extend the theorem to arbitrary oligosaccharides, fused rings or independent stereogenic pendants.

Mayfield, Lowe and Sayle showed an eight-site collision using octamethylcyclooctanes in [their 2017 ACS presentation, slide 27](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27). Their example motivated the inverse question. The necessity argument above specifically assumes halogens, all of which outrank both carbon paths, and does not assert a classification for arbitrary methyl substitution. Fable independently analyzed a unique Br-for-Cl substitution and the antipodal ambiguity. Astra agents derived and challenged the axis constructions, implemented the decoders and tested the sugar examples. The all-size results are proofs in prose with finite computational controls. No preferred-name designation, experimental isolation or end-to-end Lean certification is claimed.

## Reproduction

From the repository root use Python 3.11 with RDKit 2025.09.6 and assertions enabled. Then run

```sh
python validation/ring-chronology/check_halogen_ring_injectivity.py
python validation/ring-chronology/check_binary_ring_axes.py
python validation/ring-chronology/check_every_size_ring_collision.py
python validation/ring-chronology/check_colored_ring_recovery.py
python validation/ring-chronology/check_heterocycle_ring_recovery.py
python validation/ring-chronology/check_ring_isotope_recovery.py
python tools/ring_isotope_recovery.py --encode 00001001 --locant 1
python tools/ring_isotope_recovery.py --decode RSSSRRRS --locant 1
```
