# One complete sequence, 1,287 configurations, eleven observations

Consider the saturated cycle of 48 carbon atoms bearing one H and one Cl at every carbon. Suppose the following are the assigned descriptors in consecutive, fixed locant order. Concatenate the two lines, beginning at locant 1.

```text
SSRRSSRRSSRRSSRRSRSSRSRR
SSRSRRSRSSRRSSRRSSRRSSRR
```

**Exactly 1,287 distinct configurational stereoisomers are compatible.** Of these, 41 are achiral and 1,246 make up 623 enantiomeric pairs. Even requiring 24 chlorines on each face leaves 96 structures, four achiral and 46 pairs of enantiomers. The count includes every local hand assignment for this constitution and output. The earlier [block construction](chirality-from-ring-descriptors.md) guaranteed four examples at this ring size. Most of the inverse solutions lie outside that construction.

Mayfield, Lowe and Sayle demonstrated a smaller collision with two octamethylcyclooctanes in [their 2017 ACS presentation, slide 27](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27). Here the questions are how large a complete inverse can be and how to distinguish its members. No substitutional disorder, independent ring threading, stable conformation or experimental measurement model enters the count.

The [complete table of structures](data/ring-inverse-revision/data/configurations.tsv) supplies the hand word, mirror partner and both sets of answers for every candidate. The [decision tree in JSON](data/ring-inverse-revision/data/adjacent-tree.json) stores each question as `[starting locant, trans child, cis child]` and ends each branch with a 48-bit hand word.

## Why the count is exhaustive

At each indexed site, write a physical hand bit in the frame (previous carbon, next carbon, Cl, H). Start with an empty bit string and extend each surviving prefix by both 0 and 1. An internal site with known positions out to distance d can already be decided if its positive and negative ring paths first differ in whether their bits match their own nearest reference bits. The first such difference fixes the uppercase letter by the [uniform CHCl digraph derivation](halocycloalkane-priority.md). A later bit cannot change it. Reject a prefix only when a forced letter disagrees with the target. With no local decision, retain the prefix, however deep it is. Finally assign the complete cyclic sequence on each surviving length-48 word, including any lowercase and unassigned sites.

Induction on prefix length shows that every input giving the target survives this pruning. The final check discards exactly the remaining incorrect candidates. Of the $2^{48}$ possible indexed inputs, 9,782 reach the final cyclic comparison and 1,287 pass. The [inverse implementation](../../tools/ring_cip_inverse_count.py) accepts R, S, r, s and absence as target symbols at any size. For a symmetric target, different numbered inputs can represent the same molecule. Run `python3 tools/ring_cip_inverse_count.py --classes RRSSRRSS` to group them correctly and obtain each mirror key and a witness in the supplied numbering. This option also flags mirrors that fall outside the requested descriptor sequence. Resource usage can grow exponentially. The small-ring verifier compares it with direct enumeration. RDKit 2025.09.6 independently assigns all 61,776 individual descriptors on the 1,287 accepted stereostructures. Exclusion of all other inputs rests on the prefix proof and final cyclic checks.

No nonidentity rotation fixes the displayed descriptor word, and no rotation of its reversal equals it. A constitutional automorphism mapping one accepted input to another would have to preserve that same indexed word. Therefore the accepted inputs already represent distinct molecules in this configurational model. A mirror complements every physical hand. Traversing the ring in reverse complements every hand again, so plain reversal of the input word represents the mirror up to relabelling. The target equals its reversed word with R and S exchanged. Plain reversal therefore permutes the solution set. Exactly 41 inputs equal their own reversal. The remaining pairs account for the other 1,246 solutions.

## Eleven adjacent observations are necessary and sufficient

An observation answers whether the chlorine at locant i and the chlorine at the next carbon occupy the same relative face. It returns one bit. Ten adaptive observations can give at most 1,024 distinct transcripts, fewer than the 1,287 answers that must be distinguished. The [decision tree](../../tools/ring_face_panel_48.py) attains eleven. At each node its generator tries adjacent comparisons, applying the remaining binary decision capacity to both subsets. Every leaf of the verified tree contains one input. Sixteen inputs end after nine answers, 713 after ten, and 558 after eleven. These are worst-case decision bounds for exact observations, not estimates of laboratory cost.

If the adjacent comparisons must all be chosen before seeing an answer, **the exact minimum is fifteen**. One optimal panel uses starting locants

```text
2  3  4  5  8  9  13  31  38  39  40  42  43  46  47
```

Thus the first two tests compare 2–3 and 3–4. To prove minimality, encode every structure's 48 adjacent relations as a bit vector. Any fixed separating panel must intersect the nonzero XOR support for every pair of structures. Conversely that condition separates every pair. There are 375,317 distinct supports. Keeping only the 62 inclusion-minimal supports preserves the problem. An exact finite search branches on each possible member of a necessary support, removing satisfied supports at each step. A set of disjoint remaining supports gives a lower bound on the observations still needed. The [certificate verifier](../../validation/ring-chronology/check_ring_face_panel_48.py) rules out every panel of size fourteen and directly checks the displayed fifteen on all solutions. This fixed-panel minimum concerns adjacent pairs. The eleven-observation binary lower bound also applies when arbitrary pairs may be chosen adaptively.

To follow a tree path, run `python3 tools/ring_face_panel_48.py` for the initial pair, then pass the cumulative answers, for example `--answers ct`. A terminal result gives all 48 hand bits in the target numbering. Use `--tree` to export the whole tree or `--fixed` followed by 15 c/t answers in the order above. This decoder assumes the constitution and the displayed 48-letter assignment are known correctly.

Related results give [exact decision plans for every descriptor sequence through ten carbons](minimum-octagon-face-observations.md) and an [arbitrary-size theorem for fixed-weight block choices](weight-constrained-ring-observations.md). Within the latter 240-carbon construction, eight fixed comparisons distinguish all 210 arrangements with the 96:144 face split. That family-specific result does not count other structures that could give the same 240 descriptors.

Astra agents derived the prefix enumeration, audited the orbit argument and replayed the decision trees. Fable independently examined which pairs of sites recover the fixed-weight subfamily. The source and chemical scope of the forward rule remain as in the companion manuscript.
