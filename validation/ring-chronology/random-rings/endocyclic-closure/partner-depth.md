# How far past an alkene can a ring donor's priority depend on chemistry?

Exchange F and Br at the ends of two chains bonded to the far alkene carbon. The atom attached directly along one chain is carbon and the other is oxygen. Oxygen remains senior in both isomers. All bonds, positions and the atom inventory stay fixed. The change reverses the incoming ring ray's priority against a chlorinated tether at a shared tetrahedral donor. All atom numbers below are zero-based, and the atom immediately adjacent to the donor occupies sphere I.

## Molecular construction

For an integer n ≥ 0, put n+4 methylenes on each path between the near alkene carbon 0 and the shared donor 2. The ring thus has 2n+10 atoms. Put another n+4 methylenes on the tether from donor 2 to the comparison fork 3. The target bond is 0=1. From atom 1 the two arms are –(CH₂)ₙ₊₁X and –O–(CH₂)ₙ₊₂Y, with (X,Y) either (F,Br) or (Br,F). Fork 3 bears a saturated side chain and connects to atom 4. Atom 4 bears the same two arms with Cl at both tips. [Molecular generator](../../PartnerDepth.lean)

The matched comparator depends on the treatment of the target π copies. With retention, the comparison fork carries a second C=C, bond 3=4. It supplies the same real carbon and terminal π duplicates as the target. With counting once, 3–4 is single and both carbons have three single bonds and formal charge +1. This gives the same carbon branching without a π duplicate. The dication is a formal valence model. The neutral diene replay leaves the secondary double-bond configuration unspecified and ranks the tetrahedral rays by Rule 1a. [Rule 1a in the Blue Book](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.1.3.1)

## Why the deciding sphere is 2n+8

Follow the incoming ring ray and the competing tether outward from the donor. The first n+4 methylenes have the same continuing carbon and two hydrogens at every step. At the two forks, the branch toward atom 1 or 4 is first because it leads to oxygen. The other real carbon branch leads into a saturated chain. Under retention a terminal carbon duplicate follows the two real branches. The other ring arm supplies at least n+4 methylenes before returning to the donor, enough to match the saturated side chain through the decisive sphere.

At atoms 1 and 4, oxygen is first and the carbon arm second. Under retention the terminal duplicate ranks below the continuing carbon. The oxygen arms agree through the deciding sphere because their tips are two bonds farther out than X. Along the carbon arms n+1 methylenes precede X and Cl. At the first unequal slot the incoming ray therefore presents atomic number 9 or 35 against 17. No later sphere can alter that comparison. Counting bonds gives n+5 from the donor to atom 0, one to atom 1, and n+2 to X. The first unequal atom is at sphere 2n+8. Its address within the donor ray consists of n+5 zeroes, a one for the second-ranked carbon arm, then n+1 zeroes.

The other ring ray reaches a terminal ring duplicate along the original outward tree and ranks below both continuing rays. Hydrogen is fourth. Exchanging X and Y transposes two priorities at each occurrence of donor 2. At a fixed nondegenerate donor and alkene face the enantiomorphic double-bond descriptor flips. The immediate far-end senior ligand remains the same oxygen.

## What Lean checks

The ranked-slot theorem proves the address and sphere formulas for every n in the stated matched sibling environments. It uses the production comparator for addressed Rule 1a layers, admits arbitrary continuations after the first unequal sphere and preserves rational atomic-number labels. A separate kernel proof checks identical written bonds and permuted atom inventories of the two skeletons at every n. The link between the complete molecular generator and the matched slot environments at every n is the chemical derivation above. The molecular replay verifies that link directly at the six listed lengths. [Proof and executable replay](../../PartnerDepth.lean)

| n | Ring atoms | Distance from opposite carbon to X | First unequal donor sphere |
| ---: | ---: | ---: | ---: |
| 0 | 10 | 2 | 8 |
| 1 | 12 | 3 | 10 |
| 2 | 14 | 4 | 12 |
| 3 | 16 | 5 | 14 |
| 5 | 20 | 7 | 18 |
| 8 | 26 | 10 | 24 |

The replay checks the complete Rule 1a tables of both donor occurrences, the common slot address, both source atom identities, the opposite-end ligand order and both copy policies on the original and reflected geometry. The existing public reader is checked on each original and each reversed, reflected input. The diene's secondary alkene is given coincident endpoints in the coordinate fixture to leave its geometry unspecified. These coordinates test orientation at the target bond and donor. Checkpoint and reader results (private checkpoint; not distributed)

independent review considered a different comparison, rooted at one end of an endocyclic alkene. In its proposed saturated side-chain mimic, methyl hydrogens distinguish a real carbon from a terminal duplicate once the leading branches tie. Increasing the spacer there moves the comparison away from the root while keeping it close to the opposite carbon. In the shared-donor construction above, the comparator also matches the duplicate structure under the selected policy, and the variable arm itself grows. This is what increases the distance beyond the opposite carbon. The result concerns a donor comparison feeding seqCis/seqTrans. An all-length result for ordinary E/Z in the saturated single-alkene family would require a separate construction.

## Recorded outcomes

The bounded Lean replay passed on all 24 molecular graphs, including both donor occurrences in the 26-membered ring. Under the matched convention each of the twelve F/Br pairs changed from seqCis to seqTrans. Centres 1.0 returned the counted-once column on all 24 original geometries in both endpoint orders (48 readings). It reproduced the reversal in every dication pair and returned seqCis for both members of every neutral diene pair. The public repository reader assigned the six bromine-on-carbon dications and deferred the other eighteen original inputs. Reflection plus endpoint reversal gave the reflected result on the six assignments and the same deferrals. These reader comparisons leave the normative target-copy choice open. Per-molecule results (private checkpoint; not distributed)
