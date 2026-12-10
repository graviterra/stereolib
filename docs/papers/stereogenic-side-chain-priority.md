# When two stereogenic side chains compete at a ring carbon

Consider a saturated ring carbon bearing two constitutionally identical pendants. If the two ring directions and the common pendant have three distinct Rule 1a priorities, exactly one comparison remains. The answer can depend on the relative configurations of arbitrarily distant pendant stereocentres. In particular, changing only the last marked carbon in one chain can create an uppercase descriptor at a previously nonstereogenic ring carbon.

## Admitted structures

The graph is a neutral, isotope-free saturated monocycle containing tetravalent carbon and terminal H, F, Cl, Br or I. Every stereogenic occurrence in either pendant has four constitutionally distinct ligands and specified absolute tetrahedral geometry. Each remaining pendant carbon has two identical terminal children. Within a pendant at most one stereogenic occurrence lies at each distance from the ring focus. Linear chains of CHX units with independently chosen hands, CH₂ spacers and a terminal methyl group are examples. Both chains have the same substitution pattern. Branches satisfying these conditions are also admitted. Other ring sites need no assigned geometry for this comparison.

## Comparison theorem

Read each chain's uppercase auxiliary descriptors in order of increasing graph distance, omitting unmarked nonstereogenic sites. Write the two strings as A and B. Within each string mark every letter equal to its first letter as *like*, and every other letter as *unlike*.

1. At the first difference between these like/unlike strings, the chain with the like pair has higher priority by Rule 4b. The focus descriptor is uppercase.
2. When the like/unlike strings agree but the references differ, the chain beginning with R has higher priority by Rule 5. The focus descriptor is lowercase.
3. Equal strings, including two empty strings, give equivalent pendants. There is no tetrahedral descriptor at the focus, even if its input frame has a hand.

To see this, the identical pendant constitutions supply corresponding real nodes in every sphere, without any ring duplicates within either pendant. There are no isotope, double-bond or duplicate-node differences between them. Rule 4a sees corresponding uppercase stereogenic units at exactly the same depths. The first auxiliary on each side gives its unique Rule 4b reference, and each later occupied sphere offers a single pair to compare. Agreement of every relative pair therefore leaves only two possibilities. Identical references give identical hands at all corresponding sites. Opposite references give complementary hands at all corresponding sites. These are precisely the third and second cases. The other two ligand ranks have already been decided by Rule 1a, so only the tied pendant positions need to be ordered before applying the focus permutation sign.

For a fixed first chain with k ≥ 1 marked sites, one of the second chain's 2ᵏ hand patterns gives equivalence and one gives a Rule 5 decision. All remaining 2ᵏ − 2 give Rule 4b decisions. More precisely, for 2 ≤ j ≤ k there are 2^(k−j+1) patterns first decided by the jth marked site. The second reference is free, the relative prefix is forced, the jth relative bit must differ, and all later bits are free. Thus no fixed number of auxiliary descriptors suffices across this family.

## Computing the auxiliary hands

The [implementation](../../tools/stereogenic_side_chain_priority.py) takes an RDKit molecule and the original index of its ring focus. RDKit supplies connectivity and the local neighbor-order tetrahedral tags. The ranking uses the [constitutional digraph calculation](unicyclic-constitutional-priority.md).

At the first pendant carbon its inward branch consists of the focus with the *other three* focus arms as children. It contains both unrolled ring paths and their original duplicate leaves. On descending through any pendant carbon, form the child's inward branch by adjoining the parent carbon to all its incident branches except that child, including its own inward branch. Removing the parent–child edge partitions the original digraph tree, so this recurrence recovers exactly the inward component by induction. Sorting the four rerooted keys and applying the permutation sign to the local tetrahedral tag yields the auxiliary hand. A standalone fragment label cannot supply this information in general.

For example, take the common input frame `[C@]1([C@H](F)[C@H](Cl)C)(B)C(F)C1`, replacing B with the indicated fragment.

| B | Auxiliary strings | Decision at atom 0 |
|---|---|---|
| `[C@H](F)[C@H](Cl)C` | SR, SR | Equivalent |
| `[C@H](F)[C@@H](Cl)C` | SR, SS | S by Rule 4b at depth 2 |
| `[C@@H](F)[C@@H](Cl)C` | SR, RS | s by Rule 5 at depth 1 |

The reader classifies only the nominated focus. It rejects unresolved constitutional comparisons with other ligands, incomplete pendant geometry, and multiple stereogenic occurrences at the same pendant depth. This is a restricted mathematical derivation and executable calculation. It adds no kernel proof or external source approval.
