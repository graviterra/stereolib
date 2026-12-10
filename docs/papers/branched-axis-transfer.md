# Nine reflection axes, yet every configuration is recoverable

The [sparse-ring criterion](sparse-ring-inverse.md) is exact for the eight simple substituents in its statement. Its converse **fails** for the broader [saturated C/O/S ring reader](heterocycle-ring-recovery.md), even on a carbon-only cycle with one hydrocarbon side chain per ring carbon. The failure concerns the existence of *any* collision on a constitution, not merely the failure of a particular pair to retain its original letters.

## The constitution

Define a pendant recursively. $T_0$ is H; $T_{k+1}$ is a carbon attached outward to H and two copies of $T_k$. Thus $T_1$ is methyl and $T_2$ is isopropyl. Make a nine-carbon ring with H and $T_7$ on every carbon. Every pendant carbon has two identical outward children. Each pendant contains $2^7-1=127$ carbons. The full unlabelled graph is a saturated monocyclic hydrocarbon of formula **C₁₁₅₂H₂₃₀₄**. This is a specified molecular graph; no stable geometry, synthesis or experimental isolation is asserted.

All nine ring carbons are active and each is fixed by a different constitutional reflection. Nevertheless, **no two inequivalent configurations have the same complete indexed descriptor array**. Of the 512 indexed hand words, 402 give arrays with just one preimage, and 110 form 55 pairs with the same array. Each pair consists of two numberings of one molecular configuration. There are 30 configurations under signed dihedral equivalence and 30 distinct descriptor arrays up to ordinary dihedral reindexing.

## The priority change

Use the ordered frame (previous ring carbon, next ring carbon, H, $T_7$). In an arm opened at the focus, let $K_0$ be the duplicate carbon with three zero placeholders. Make $K_{j+1}$ a real carbon whose children are H, $T_7$, and $K_j$. At distance $d$ along the positive arm the inward and outward ligands are $K_{8+d}$ and $K_{8-d}$. Compare the trees in descending atomic-number sphere order, sorting sibling trees before concatenating the corresponding rows. The focus has two copies of $K_8$, both above $T_7$.

| Donor distance | Descending priorities | First row distinguishing outward ligand from $T_7$, root at row zero | Positive-arm reference for hand 0 |
|---:|---|---:|:---:|
| 1 | inward, outward, $T_7$, H | 7 | R |
| 2 | inward, outward, $T_7$, H | 7 | R |
| 3 | inward, $T_7$, outward, H | 6 | S |
| 4 | inward, $T_7$, outward, H | 5 | S |

Reflection exchanges the ring slots, so the negative-arm letter for the same donor hand is opposite. Flipping either donor's hand complements its letter. The paired letters at distance $9-d$ have the same XOR as those at $d$, because reflection swaps the physical donors. A Rule 4b difference occurs precisely when this XOR changes from the first pair's XOR. Therefore no first difference can occur past distance four.

The depth-three crossing is already before the midpoint. A real pendant has outranked a ring direction *before* its donor reaches the terminal carbon. The simple methyl argument removes a change at the last donor only. For example the two uniform CHCl nine-site witnesses with hands `000010010` and `000100001` give `SsRRRRSSS` and `SsRSSSRRR` on the branched ring. This example of separation alone would not establish injectivity.

## Exhaustive finite proof

The [checker](../../validation/ring-chronology/check_branched_axis_counterexample.py) first forms the positive and negative donor letters from the four rows above. It tests the first unlike pair of like/unlike comparisons, or Rule 5 if only the references distinguish the arms, and records absence if neither does. At each of all 512 hand words it independently evaluates the complete [C/O/S forward reader](../../tools/heterocycle_ring_recovery.py), including the full pendant trees and both complete unrolled ring arms. The two evaluations agree at all 4,608 sites.

For configurations take the least rotation of either the hand word or its reversed, bit-complemented word. For descriptor arrays use rotations and ordinary reversal, preserving case and absence. Both sets have size 30. The checker also separately verifies that every exact indexed fiber contains a single canonical configuration. Thus the loss of the simple-substituent converse is proved within the specified forward rules, without assuming any inequality between pendant and ring priorities away from the focus.

## Which implication still holds?

For this full reader a collision still **requires** at least eight active sites and at least two reflections fixing active sites. The [single-axis argument](primitive-ring-recovery.md#reading-a-reflection-axis) already supplies the reflection bound without any assumption about where a pendant falls in the ligand order.

For the active-site bound, if several reflections fix active sites but fewer than eight sites are active, the [decorated-polygon argument](sparse-ring-inverse.md#recovery-and-the-small-sizes) shows every active site lies on an axis. For odd active count the constitutional group then includes one-step rotations; for even count it includes two-step rotations. All reflections through active vertices occur in either case. Choose the order of the two side trees consistently by constitutional rank. Through the midpoint each positive donor letter is its hand XOR a fixed bit, determined by the occurrence ranking. The negative donor letter uses the opposite fixed bit by reflection. For a given focus, allow the fixed bits through the midpoint to be *arbitrary*. For odd counts there is one such list up to rotation, and for even counts there are at most two, one for each focus parity. The focus permutation can also exchange R and S (or r and s) uniformly at that index; this known change cannot alter any indexed fiber.

For active counts three through seven the checker enumerates all 94 choices of these lists across the five sizes, including choices that might not arise from any actual pendant trees. For every choice, hand words with the same array are in the same orbit under the guaranteed rotations and signed reflections. Zero, one and two active sites are already covered by the single-axis argument. Thus the full reader retains the small-size and single-axis sufficient conditions for recovery. The nine-site example shows why those conditions cannot serve as a complete characterization in the larger domain.

## Why nine is the first possible failure

At eight active sites the sparse criterion still holds throughout the branched domain. The only case to prove is the existence of a collision when at least two active-fixing reflections survive. The fixed active sites are equally spaced in active steps. Because eight is even, each active-fixing reflection fixes two active sites. Thus the possibilities are eight poles (four such axes) or four poles (two such axes).

If every active site is a pole, rotations by two active steps are guaranteed. There are four donor-pair distances through the midpoint. Allow arbitrary positive-arm zero-hand signs at these four positions, separately at even and odd foci. For each of the $2^8=256$ mask pairs the checker finds two hand words with identical indexed output that are inequivalent even under the full signed dihedral group. Known focus-dependent letter flips do not affect equality. The finite test therefore also covers constitutions with only the smaller group.

If four sites are poles, begin the active numbering at a pole so that positions 0, 2, 4 and 6 are the fixed sites. In the frame with constitutionally ordered side groups, take the following two indexed hand words:
```text
00101101
10000111
```
They agree at every nonaxial site, where Rule 1a resolves the arms solely from the constitution, so all four nonaxial primary letters agree. At each pole the first donors are the two immediately adjacent nonaxial sites. These references have the same hands *and* the same occurrence-specific rankings in both inputs: the constitution, focus and path have not changed. Regardless of the rankings, a first Rule 4b decision occurs where the mirrored donor-hand XOR first differs from the reference hand XOR. At the four poles in order the first such distances in active steps are 4, 2, 4 and 2 in both inputs. Every deciding donor is axial (at distance four the two occurrences are of one antipode). All axial hands flip between the inputs, so both deciding auxiliary letters flip and exactly one still matches its reference. The winning direction reverses, cancelling the flip of the focus hand. Thus all four axial letters also agree. The checker verifies the distances and verifies that no signed dihedral relabelling, even one ignoring the colours, maps these inputs to one another. No comparison uses a prescribed order of pendant and ring ligands.

Together the small cases, the universal eight-site collisions and the nine-site counterexample establish the smallest possible active count at which the sparse classification can fail in the full reader.

## Independent priority controls

Run the checker with `--rdkit` to repeat two independent RDKit 2025.09.6 comparisons. In each, use the 19 backbone atoms of the opened path (two terminal atoms and the 17 intervening real ring occurrences), and attach $T_7$ at every real occurrence. Assign the specified zero hand at positive distances 1 through 4, accounting for RDKit's hydrogen slot in its local atom order. With each end carbon carrying three dummy atoms of atomic number zero, RDKit reads **R, R, S, S**. A second acyclic hydrocarbon with ordinary methyl end caps gives the same four readings. These controls verify the sign reversal independently on the opened graphs. They are not a whole-cycle RDKit enumeration. The 512 cyclic arrays above were verified with the repository forward reader and the separate four-distance comparator.

A separate attempt to label the intact cycle at a single site reached RDKit's specified budget of 400 million recursive iterations without returning a letter. An unrestricted nine-site trial was stopped after six minutes. Neither attempt contributes a cyclic RDKit assignment to the evidence.

The [Boolean collision checker](../../tools/branched_ring_collision_sat.py) independently encodes two complete hand words, equality of their final arrays, and exclusion of every stereochemical ring isomorphism. For this nine-site constitution the [solver-independent replay](../../validation/ring-chronology/check_ring_unsat_proof.py) regenerates the formula with 892 variables and 3,538 clauses, then checks a stored 14,291-step refutation by unit propagation. This proves unsatisfiability of the encoded collision problem. The forward-rule derivation supplies the chemical interpretation of the encoding.
