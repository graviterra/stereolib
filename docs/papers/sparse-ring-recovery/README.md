# One methyl position changes what a complete CIP array can identify

[Full proof](../sparse-ring-inverse.md)

Consider two hydrocarbons, each with 48 methyl groups on a 96-carbon ring. Both have formula C₁₄₄H₂₈₈. In the first, one CH₂ separates each successive pair of methyl-bearing sites. In the second, a single methyl sits one bond along the ring from its position in the first structure. Read exactly the same 48 letters, in cyclic order at the methyl-bearing sites:

```text
SSRRSSRRSSRRSSRRSRSSRSRRSSRSRRSRSSRRSSRRSSRRSSRR
```

On the equally spaced constitution, **exactly 1,287 molecular configurations** give these letters. On the second constitution **exactly one** does. Its hand word is `101100110011001101001011001011010011001100110011` in the frame and numbering used by the [molecular replay](../../../validation/ring-chronology/check_methyl_ring_spacing.py). Both configurations and numbering are specified graph inputs. No physical methyl migration or synthesis is asserted.

## Why changing one position is enough

The uniform constitution inherits every active-site assignment and molecular equivalence of the [48-site inverse](../exact-48-ring-descriptor-inverse.md). The [subdivision proof](../subdivided-ring-inverse.md) explains why inserting one CH₂ between all neighbouring active sites preserves even the lowercase and absent outcomes. Once one methyl position changes, there is one one-bond gap and one three-bond gap. They meet at a methyl-bearing carbon. Every symmetry would have to preserve both exceptional gaps individually, fix their common endpoint and preserve its two directions. Only the identity can do that. The two arms at every methyl-bearing carbon are now constitutionally distinct. Each site's letter therefore reports its hand independently of the others. All $2^{48}$ uppercase arrays are attained exactly once on the indexed second constitution. This conclusion is deductive; we did not enumerate $2^{48}$ inputs.

A third constitution with alternating one- and three-bond gaps retains rotations, but no reflection fixes a methyl-bearing site. Its active letters also determine each hand directly. For the same 48-letter target its unique **indexed** hand word is `100110011001100111100001100001111001100110011001`. This third example distinguishes rotational symmetry from the particular reflections that obstruct recovery. The [recalculated table](../data/sparse-ring-recovery/methyl-spacing-48.tsv) supplies all three arrays for each of the 1,287 saved hand words.

The smallest member of the one-position edit provides a named control. At three substituents, 1,3,5-trimethylcyclohexane becomes [1,2,4-trimethylcyclohexane](https://pubchem.ncbi.nlm.nih.gov/compound/91517). The replay obtains eight distinct stereochemical InChIs for the latter. Its S,S,R assignment in locant order reproduces the InChI recorded for [(1S,2S,4R)-1,2,4-trimethylcyclohexane, PubChem CID 12536912](https://pubchem.ncbi.nlm.nih.gov/compound/12536912). The three-site example tests the direct inversion; the ambiguity threshold of eight has not been reached.

## The classification

At each carbon of a saturated carbon monocycle put either two H atoms, or one H and one of Me, NH₂, OH, F, SH, Cl, Br or I. Write $A$ for the number of substituted sites. The [classification theorem](../sparse-ring-inverse.md) gives an exact criterion for the existence of **any pair** of inequivalent configurations with the same complete indexed array on that constitution. There must be at least eight substituted sites and at least two different constitutional reflections fixing a substituted site. Each of these two conditions is necessary. Together they are sufficient. The proof gives examples on every constitution meeting them. A reflection that fixes only CH₂ carbons or bond midpoints contributes zero. A reflection fixing two substituted carbons counts once.

The same proof gives a correspondence of complete inverse sets for two constitutions whose symmetries act identically on their cyclically ordered substituted sites. A hand outside the reflection axes is matched by its primary letter. A hand on an axis is matched in the cyclic frame. Unequal spacer lengths cannot generally be discarded before finding the symmetries.

[Mayfield, Lowe and Sayle, slide 27 of their 2017 ACS presentation](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27) already showed that stereoisomeric octamethylcyclooctanes can have the same eight letters. Uniformly subdividing their two examples preserves the published sequence `RSRRSRSS`. Moving one methyl on the subdivided constitution changes the two computed words to `RSSRRRRS` and `RSRSRRRS`. Our result classifies when any such pair exists throughout the stated family. The [IUPAC Blue Book, Chapter P-9](https://iupac.qmul.ac.uk/BlueBook/P9.html) gives the underlying sequence rules. The classification is a proof in prose with computational controls. Preferred IUPAC names, arbitrary pendant stereochemistry, fused ring systems and experimental feasibility remain outside its scope.

Fable independently examined the one-methyl edit and identified its smallest named example. Astra agents wrote and challenged the general proof, checked the worked examples and tested the symmetry correspondence for complete inverse sets.

The [branched-ring study](../branched-ring-identification/README.md) shows precisely where this symmetry-only test first fails outside the simple-substituent domain. It also gives a one-arm record that recovers the configurations of all supported branched monocycles.

## Replay

Use Python 3.11 and RDKit 2025.09.6 with assertions enabled. From the repository root run the commands below. The first checker compares the half-ring calculation with complete digraph walks and compares the decision with molecular symmetry classes. The second checks which substitutions and uniform subdivisions preserve descriptors. The third rebuilds the three hydrocarbon series as explicit molecular graphs and labels them independently with RDKit.

```sh
python validation/ring-chronology/check_sparse_ring_injectivity.py
python validation/ring-chronology/check_simple_ring_projection.py
python validation/ring-chronology/check_methyl_ring_spacing.py --panel docs/papers/data/ring-inverse-revision/data/configurations.tsv --output replay.tsv
cmp replay.tsv docs/papers/data/sparse-ring-recovery/methyl-spacing-48.tsv
python tools/sparse_ring_injectivity.py Me H Me H Me H Me H Me H Me H Me H Me H
```

The command-line classifier accepts one symbol per physical ring carbon in cyclic order. H denotes a CH₂ carbon. A nonunique verdict includes two explicit hand words with matching descriptors. Dots in the hand strings denote CH₂ positions. The decision takes linear time in physical ring size. Calculating all letters or constructing witnesses may take longer.
