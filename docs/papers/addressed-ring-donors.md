# A remote choice of bromination site selects which near-ring hand determines E/Z

For a fixed set of tetrahedral configurations, an ordinary alkene descriptor can report any one of several side-chain hands. In the four-position example below, move a gem-dibromo group to the indicated position on each of two matching branches. The alkene carriers keep the same pairing and all tetrahedral inputs keep the same local configurations.

| Pair of sites brominated | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| Carbons beyond each site | 4 | 2 | 2 | 3 |
| Hand bit at the corresponding CH(I) pair | 0 | 1 | 0 | 1 |
| Ordinary alkene descriptor | Z | E | Z | E |

The middle two substitutions modify tails of identical length. Moving the bromines between them reverses the alkene descriptor. The distinction between those positions is carried by the branches closer to the ring. The two changes give constitutional isomers with the same formula. Every row of four prescribed letters can be obtained by choosing the four hand bits before changing the position of the bromines. The four examples have formula C₆₅H₁₀₈Br₄Cl₅F₃I₈. The supplement includes their full, round-tripped isomeric SMILES in observations/four-leaves.tsv.

## The order of simultaneous stereocentres

The Blue Book ranks nodes by sphere, then by the order inherited from their parents. Rule 4b pairs the auxiliary hands with a reference. Where two routes at the first fork have strict constitutional priority, that earlier ranking fixes which later donor is compared first within a sphere. Descendants of a senior parent retain precedence even if a donor on the junior route also makes a like pair. A comparison of like-pair counts alone can therefore lose the assignment. Mata and Lobo introduced the reference-descriptor method. [IUPAC P-92.1.5](https://iupac.qmul.ac.uk/BlueBook/P9.html#920105) · [IUPAC P-92.5.2, especially example 4](https://iupac.qmul.ac.uk/BlueBook/P9.html#920502) · [Mata and Lobo, 2005](https://doi.org/10.1016/j.tetasy.2005.05.037)

A small family shows this effect directly. Take an exocyclic =C(F)Cl group on a ring of $2d+2$ carbons, $d\ge3$. On either ring arm its first neighbour is a CH bearing a side chain –(CH₂)$_{d-2}$–CH(F)Cl. From that same neighbour the ring continues through $d-2$ methylenes to CH(X). A single methylene connects the two CH(X) sites. Each arm presents a pendant and a ring stereocentre together in sphere $d$. The first unequal child rows are (Cl,F,H) on the pendant route and (X,C,H) on the ring route. Thus F at X selects the pendant hand first and I selects the ring hand first.

There are fixed choices of the six tetrahedral frames for which each arm has one like and one unlike pair in this sphere. In a specified carrier frame the two compounds both give E. Inverting the two pendant hands gives Z for X = F and E for X = I. Inverting the two ring CH(X) hands gives E for F and Z for I. Substitution transposes the two outward ranks at both reference centres and also transposes the two donors' comparison order. Those two changes can cancel in the final descriptor. The intervention reveals which pair of sites actually decides it. Proof and all-length construction (unpublished) · [Molecular replay](../../validation/ring-chronology/check_simultaneous_exocyclic_donors.py)

## Arbitrarily many selectable positions with three tail lengths

Choose a height $h\ge1$, giving $m=2^h$ leaf positions, and a spacer length $L\ge1$. Use a $2h+8$-carbon ring bearing an exocyclic =C(F)Cl group. The two immediate ring neighbours of the alkene each carry H and a separate copy of the same full binary carbon tree. All other ring carbons are methylenes.

* Each internal fork bonds to its parent, two children and a halogen. Successive fork levels carry F, Cl and Br, repeating from the ring outward.
* Each leaf is CH(I) with a chain of $L$ methylenes followed by the selectable CH₂, then a tail of two, three or four carbons ending in methyl. To select an index $j$, replace the selectable CH₂ by CBr₂ on leaf $j$ in **both** trees.
* Give the root of each tree type 0. A fork of type $i$ has child types $i+1$ and $i+2$ modulo three, in that order for indexing. The tail beyond the selectable site has $i+2$ carbons for leaf type $i$. These types describe ordinary molecular constitution. No atom labels or isotope marks enter the priority comparison.
* Pair exterior Cl with the first ring arm. Give the first ring neighbours opposite occurrence hands. Set corresponding fork frames opposite under the arm correspondence. Give both copies of each leaf the same hand, independently for each leaf index. In the generator the first reference hand is R, and an R leaf encodes 0 while S encodes 1.

**Why three tail lengths suffice.** Write $v_i(q)$ for the three tail counts in an unmarked height-$q$ subtree of type $i$. At a leaf $v_i(0)=e_i$, and $v_i(q+1)=v_{i+1}(q)+v_{i+2}(q)$ with subscripts modulo three. Induction gives

$$
v_i(q)=\frac{2^q-(-1)^q}{3}(1,1,1)+(-1)^q e_i .
$$

The counts in two different sister types differ by replacing a single shorter tail by a longer one. Thus the carbon totals in a sphere beyond the shorter terminus differ. If Rule 1a still tied through that sphere, its corresponding rows and their carbon totals would be equal. Every unmarked fork therefore has constitutionally distinct daughters. At an ancestor of the selected leaf, (Br,Br,C) outranks (C,H,H) before any tail terminates. Following the senior daughter at every fork leads to the selected leaf.

**Why two lengths eventually fail.** Keep the full binary topology, the common fork decoration at each depth and the requirement that all forks be constitutionally strict. From height three onward there is an unmarked height-two subtree. With only two tail types, its two bottom forks each need one daughter of each type. Their parent would have two constitutionally identical daughters. Three terminal types are minimal under these hypotheses. The construct uses $O(2^h(L+1)+h)$ atoms, linear in the number of selectable hands for fixed $L$.

**Why the chosen hand decides.** At the first near-ring neighbour the fork carbon outranks the real root, which outranks the onward methylene, with H last. At a fork its ligand towards the ring and the two child ligands differ by the atomic environments of the preceding and following levels. The immediate leaf ligands rank I > parent fork carbon > first methylene > H, independent of selection. Constitution and unit types match on the two arms. Corresponding earlier forks can switch auxiliary hand when the selection moves, but both switch together. Opposite fork hands compared to opposite references give identical like/unlike results. At sphere $h+2$ the selected leaf now appears first on each side. Its two hands are equal, so exactly one matches its reference. Cl is independently senior outside the ring. The bond therefore gives Z for the R leaf and E for the S leaf in the specified carrier frame.

The brominated carbon lies $L+1$ bonds farther from the alkene root than the decisive hand. Even with four near-ring leaf positions and their configurations fixed, a change in the constitution outside any proposed fixed radius can select a different ordinary descriptor. The proof uses molecular graph distance. Physical conformations, an experimental switching process and preferred names are outside the construction.

**A one-sided substitution changes the deciding rule.** Retain just one of the two gem-dibromo sites. Both arms still reach this tree, but the arm entering it at the adjacent ring neighbour encounters the extra Br atoms in sphere $h+L+4$. Before this point the affected tail rows match. The first difference replaces H by Br on the near side. Rule 1a selects that arm and the leaf hands cease to influence the letter. Thus the two matching substitutions are necessary for this specific bromination scheme to select a hand while maintaining a constitutional tie. All 96 one-sided controls reproduced that rule and sphere, including a 24-methylene delay. [Single-mark replay](../../validation/ring-chronology/check_single_marked_ring_donors.py)

## What the counts mean chemically

There are $2^m$ possible sequences of the $m$ bond readings. Reading the central bond under every selection recovers all $m$ leaf bits. If only these selections can be made, even an adaptive procedure needs $m$ readings in the worst case. An unqueried bit can be reversed on both arms without changing a previous answer.

The count also has a single-constitution interpretation. The unique ring and exocyclic double bond identify the root. Removing the two identifiable gem-dibromo decorations restores the unmarked tree shapes. Every fork there has constitutionally distinct daughters, so every permissible correspondence preserves each leaf index, even if it exchanges the whole ring arms. Distinct choices of the bromination index are consequently distinct constitutional isomers. At one **fixed** index, two different words cannot describe the same stereoisomer since each leaf pair has the same constitutionally strict hand on both arms. Mirror correspondence would require complementing every leaf hand. Complementation reverses the selected E/Z reading, whereas spatial reflection preserves this ordinary E/Z descriptor because the like/unlike relationships and alkene carrier pairing survive reflection. Thus the $2^m$ structures at that one constitution are pairwise diastereomers. Exactly $2^{m-1}$ have each bond letter.

At four and eight leaves, respectively, RDKit distinguished all 4 and 8 positional constitutions after removing stereo tags. At one fixed selection its canonical isomeric SMILES separated all 16 and 256 hand patterns from each other. The explicit mirrors gave disjoint sets. All 544 strings from the two sizes retained the expected E/Z on reading them back with modern stereo perception.

## Reproduction and scope

Use Python 3.11 and RDKit 2025.09.6. Set CP to the compiled stock Centres 1.0 core and Guava 13.0 for the Java replay. The physical-frame tables are regenerated by the three export commands. The addressed table has 2,152 rows, covering all binary hand settings and all selected positions at two, four and eight leaves, plus delayed and sixteen-leaf controls. The second panel has 608 rows, including 128 probes with analytically predicted effects of donor inversion. RDKit and Centres share CIP implementation history. The proof supplies the general result. [Addressed molecular generator](../../validation/ring-chronology/check_addressed_ring_donors.py) · [Published Centres source revision](https://github.com/SiMolecule/centres/tree/aaed608ee1d917fcd5f72964d9ca6227bd790804)

```sh
mkdir -p tmp/classes
python3 validation/ring-chronology/check_addressed_ring_donors.py --export-centres tmp/addressed.tsv
python3 validation/ring-chronology/check_simultaneous_exocyclic_donors.py --export-centres tmp/pairs.tsv
python3 validation/ring-chronology/check_single_marked_ring_donors.py --export-centres tmp/one-mark.tsv
python3 validation/ring-chronology/check_sparse_exocyclic_pendant_donors.py
javac --release 17 -cp "$CP" -d tmp/classes validation/ring-chronology/{CentresProbe,MixedRingOrderOracle}.java
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/addressed.tsv
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/pairs.tsv
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/one-mark.tsv
```

The public reader retains each real donor occurrence, orders occupied sibling branches using their full constitutional ranks, and compares the resulting lists sphere by sphere. For simultaneous donors the late-rule certificate requires strict earlier-rule precedence at its occupied forks. Constitutionally equivalent donor-bearing daughters can require multiple reference descriptors, reordering by like/unlike pairs, or an additional stereogenic unit. Such a case remains outside this certificate. [Reader](../../tools/exocyclic_ring_priority.py) · [Boundary controls](../../validation/ring-chronology/check_sparse_exocyclic_pendant_donors.py)

The subsequent twin-fork construction resolves a class of constitutionally identical, independently configured twigs. It gives a Rule 4a comparison, a proof of equivalent arms, and a restricted Rule 4c comparison. [Successor study](twin-fork-order.md)
