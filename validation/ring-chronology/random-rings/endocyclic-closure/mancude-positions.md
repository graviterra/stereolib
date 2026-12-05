# A fused-ring Rule 1a counterexample in the Blue Book

In P-92.1.4.4 the Blue Book draws three Kekulé structures of a fused nitrogen heterocycle and prints a duplicate-atom label at each of its ten sites. The repository's existing whole-matching mean gives 19/3 at C-3 and C-8 in every drawing. The printed value at each site is 13/2. The discrepancy can reverse the predicted E/Z descriptor of a constructed alkene on fixed coordinates. [Blue Book P-92.1.4.4](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.1.4.4) · [Numbered figure](https://iupac.qmul.ac.uk/BlueBook/P9gif/P92144b.gif) · [Raw molecule and executable replay](../../BlueBookMancudePositions.lean)

| Site | Possible partners in the three drawings, in printed order | Whole-matching mean | Printed label | Distinct-position mean |
|---|---|---:|---:|---:|
| C-1 | N-2, N-2, N-9 | 7 | 7 | 7 |
| C-3 | C-4, C-4, N-2 | 19/3 | 13/2 | 13/2 |
| C-4a | N-9, C-5, C-4 | 19/3 | 19/3 | 19/3 |
| C-8 | C-7, N-9, C-7 | 19/3 | 13/2 | 13/2 |

A remote change in a Kekulé drawing can leave the partner at a given site unchanged. C-3 has two possible local positions, one C and one N. The existing evaluator counts the C position twice. C-4a also shows why averaging once per distinct element would fail. Its two different carbon neighbours each contribute once, alongside one nitrogen. The replay completes the drawing's open bond at C-1 with methyl and checks every printed label in each of the three drawings. [Replay and locant mapping](../../BlueBookMancudePositions.lean)

## Which partners enter the average

For a localized component whose written double bonds are a perfect matching, a neighbour contributes exactly when the remaining vertices can still be perfectly matched after removing the attachment and that neighbour. Lean proves that this test accepts a partner if and only if some whole-component perfect matching pairs those particular atoms. Each accepted atom occurs once in the average. On an eight-membered perimeter with a 0–4 fusion bond, both ends of that bond are neighbours but deleting them leaves two three-atom paths. The checker excludes that edge in both alternating drawings of a valence-admitted cation. [Evaluator](../../../../TetraStereo/Engine/RingMancudePositions.lean) · [Perfect-matching equivalence](../../MancudePartnerMatching.lean)

The public functions `ringMancudePositionLabel?` and `ringMancudePositionArms?` expose the local label and the first decisive sphere of a ligand comparison. A subsequent extension handles simple odd carbon circuits with one mobile electron pair. [Odd-circuit source replay](odd-mancude-vacancy.md) The previous authoritative comparator and the sphere audit that reconstructs it implement the whole-matching mean. Their equivalence theorems continue to apply to that calculation. This counterexample rules out interpreting those theorems as universal agreement with the printed IUPAC labels. [Public API](../../../../TetraStereo/Engine/PublicAPI.lean)

## An alkene on which the error changes E/Z

One alkene carbon bears the fused ligand through C-3 and a 2-pyridyl ligand. The other bears F and H. With the fused ligand and F on the same side, the whole-matching mean gives E and the position average gives Z. At sphere II, the former ranks 2-pyridyl first because its π duplicate has value 13/2, above 19/3. The position reader ties the arms through sphere III and ranks the fused ligand first at IV. Exchanging the F and H sides gives Z and E respectively. All six combinations of Kekulé drawings give these outcomes under both fresh and entered endpoint histories. These are calculated assignments on a constructed geometry. The source supplies atomic labels for the fused fragment. [Constitution, geometry and assertions](../../BlueBookMancudePositions.lean)

## What can distinguish two copies on the same ring return

An ordinary isolated alkene can supply a ring-closure copy and a π copy of the same atom. Under the represented-atom Rule 1b reading their distances coincide. Both have zero duplicate mass in the compiled key. Their constitutional comparison against every possible probe is identical exactly when their Rule 1a labels have the same numeric value, assuming the π label exists. Under the attachment-distance reading the closure wins an ordinary return to an earlier atom. independent review proposed isotope substitution as a control. Carbon-13 at the starting atom of either saved alkyl-ring scaffold preserved the tie under the represented-atom reading. [Complete-key theorems](../../ReturnDuplicatePriority.lean)

In pyridine, returning through a written multiple bond can instead give a π label of 13/2 against an ordinary closure copy of C or N. In the counterfactual that retains exactly one of these two siblings, the larger label wins at the copy's sphere even through arbitrarily many ancestors and rerankings of the other branches. This follows from the addressed prefix order and tracking a count of the differing label. On the six-membered ring the first difference occurs at sphere VI. Reassembling both siblings reproduced the original complete Rule 1a arm in all 24 graph/path presentations. These comparisons isolate what the two copies contribute. IUPAC's choice of root on the disputed endocyclic alkene remains open. [Whole-arm theorem](../../ReturnDuplicateArm.lean) · [Molecular replay](../../ReturnDuplicateReplay.lean)
