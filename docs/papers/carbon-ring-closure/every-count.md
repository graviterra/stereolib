# Exactly k pre-existing stereocentres can all change letter on closing one bond

For every positive integer *k*, a saturated acyclic hydrocarbon with exactly *k* stereocentres admits one carbon–carbon ring closure that reverses all *k* absolute R/S descriptors. The old tetrahedral frames are retained, and the result holds for every choice of their hands. In particular, every positive **odd** number of reversals occurs as well. The construction uses ordinary carbon and hydrogen and never reaches a stereochemical sequence rule.

## The molecules

Take a spine with vertices numbered 0 through 2*k*+1. Attach ethyl at vertex 0 and methyl at the other end. Attach one methyl group to each **internal even** vertex 2, 4, …, 2*k*. Leave the internal odd vertices as methylenes. Add the single bond from 0 to 2*k*+1, with the corresponding loss of one implicit hydrogen at each of those two endpoints. Neither endpoint was stereogenic in the open molecule. The carbon count is 3*k*+5. The formulas are C(3*k*+5)H(6*k*+12) before closure and C(3*k*+5)H(6*k*+10) after closure, with parentheses denoting subscripts.

Fix an old centre at vertex 2*j* and call its arm toward decreasing indices the left arm. In both constitutions each spine arm outranks pendant methyl, which outranks H. Only the relative order of the two spine arms can change. Define *a* = 2*j* and *b* = 2(*k*+1−*j*). In the open chain these are the distances to vertex 0 on the left and to the terminal methyl beyond vertex 2*k*+1 on the right. Both distances are even.

## Proof by the first unequal sphere

Compare each arm with an indefinitely continued alternating chain of CH(Me) and CH₂, starting at the old centre in either direction. Their ordered atomic-number rows are identical until a departure from this repeat is visible. The [IUPAC rules for ordering spheres and children of a parent](https://iupac.qmul.ac.uk/BlueBook/P9.html#920105) suffice.

**Open chain.** At distance *a* on the left, the expected CH(Me) is replaced by CH₂. Its forward row is [C,H,H]. At distance *b* on the right the expected CH(Me) is replaced by terminal methyl with row [H,H,H]. Both rows rank below [C,C,H] at an ordinary CH(Me). If the distances differ, the side departing earlier loses. If *a* = *b*, the left CH₂ outranks the right methyl. Thus the left arm wins exactly when *a* ≥ *b*.

**Closed ring.** Against the same repeat there are two enriched positions. Vertex 0 now has ethyl where the reference has methyl. The former odd endpoint at vertex 2*k*+1 is now CH(Me) where the reference has CH₂. If *b* ≤ *a*, the right arm reaches this odd vertex at distance *b*−1. Its row [C,C,H] wins in sphere *b* against the ordinary left [C,H,H]. If *a*+2 < *b*, the left arm reaches the even endpoint followed by the odd endpoint. At sphere *a*+2, the continuing backbone's [C,C,H] outranks the opposite ordinary [C,H,H], and the ethyl branch's [C,H,H] also outranks the opposite methyl's [H,H,H]. No earlier sphere differed.

The remaining case is *a*+2 = *b*. Here the odd endpoint is antipodal to the focus. The arms reach this **same carbon** at distance *a*+1. Its forward row is [C,C,H] from either direction. In the adjacent group of children from the preceding parent's side branch, the left ethyl gives [C,H,H] and the right methyl gives [H,H,H]. The left arm wins. The two arms are explored independently, so encountering a common antipode does not make it a duplicate of the focus. The farthest deciding sphere is at most *k*+2, strictly before returning to the focus after 2*k*+2 bonds. This includes the four-membered ring at *k* = 1.

The closed left arm therefore wins exactly when *a* < *b*. Every old site exchanges its two highest ligand priorities. Because no old site changes its ordered bonds or tetrahedral hand, each uppercase descriptor reverses. The only CH sites in the open graph are the *k* designated vertices, all have four distinct ligands by the argument above, and no quaternary carbon is present. This proves exact cardinality. Hand assignments at indexed sites can be counted as bit strings even when molecular symmetry identifies some resulting stereoisomers.

## A quick check

For *k* = 3, number the eight spine carbons from 0 to 7. The three old centres are 2, 4 and 6. Their arm comparisons can be read without generating stereochemical names.

| Old site | (*a*, *b*) | Open winner | Closed winner | First unequal closed sphere |
|---|---|---|---|---|
| 2 | (2, 6) | right | left | 4 |
| 4 | (4, 4) | left | right | 4 |
| 6 | (6, 2) | left | right | 2 |

The [replay](../../../validation/ring-chronology/check_every_carbon_closure_count.py) compares both predicted directions against RDKit's CIP reader for *k* = 1 through 32 and at 63, 64 and 127. It checks every one of the 1,022 indexed hand assignments at *k* = 1 through 9. For *k* through 10, the [independent Rule 1a reader](../../../tools/unicyclic_constitutional_priority.py) also recovers the predicted deciding sphere for each closed site. These are graph edits with retained local parity. Kinetics, yields, and energy minima are outside the claim.
