# What changes when the digraph is constructed from another atom?

C-1 in the 68-atom alcohol of Blue Book P-92.2.2 example 1 is S on the published drawing. Use the identical molecule and coordinate frame, construct a digraph at another atom, then follow a real path back to C-1. The auxiliary comparison at C-1 can give R for two different reasons. [IUPAC drawing and ranked ligands](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.2.2) · [Raw graph and frame](../../../../TetraStereo/Examples/BlueBookRingDuplicate.lean)

| Construction and path to C-1 | Measure from construction root | Measure from C-1 in the retained tree |
|---|---|---|
| C-1 | S, Rule 1b | S, Rule 1b |
| C-3 → C-2 → C-1 | R, Rule 1a | R, Rule 1a |
| C-11 → C-10 → C-1 | R, Rule 1b | S, Rule 1b |

At C-3 both readings already agree on the atomic-number priorities. Rebuilding at C-1 changes the ranked ligand and the hand. At C-11 the atomic-number columns tie, and moving the distance origin alone reverses the order of the two carbon ligands. In each case the reader compares oxygen against both carbon arms and both arms against hydrogen before reading the hand. These two paths distinguish three proposed procedures using just the pair of hands in the table. With the paths ordered C-3 first, C-11 second, retaining the construction distances gives (R,R), measuring from the auxiliary gives (R,S), and building afresh at C-1 gives (S,S). [Molecular witnesses](../../Rule1bReconstructionWitness.lean)

## All construction roots

Each cell counts real C-1 occurrences after building the digraph separately from each of the 68 physical atoms. Both metrics use the same four reoriented components within each construction. The same counts hold for the control with carbon-13 at C-10 and carbon-12 at C-2.

| First deciding rule | Construction / auxiliary hand | Physical construction roots | C-1 occurrences |
|---|---|---:|---:|
| 1a | R / R | 20 | 60 |
| 1a | S / S | 18 | 36 |
| 1b | R / S | 24 | 24 |
| 1b | S / S | 6 | 6 |

Rebuilding at C-1 always gives S in this frame. It therefore disagrees with the retained construction-distance reading at 84 of the 126 occurrences and with the retained auxiliary-distance reading at 60. The two retained-tree measurements disagree at 24.

The replay checks each path, its root class, its two complete orders as determined by the carbon comparison and the outer-rank checks, and the rule that first distinguishes the carbon ligands. It also checks that the multiset of paths ending at C-1 equals the reversal of the previously kernel-certified inventory of paths starting at C-1. Full-table counts here come from the executable replay. The three rows in the first table are kernel-checked independently from the census. [Complete replay](../../Rule1bReconstructedRoots.lean) · [Earlier inventory](closure-staged-reports.md)

## Which occurrences can rebuilding preserve?

For every input admitted by the formal single-bond ring model, reversing a simple bonded path gives a bijection between the real occurrences of atom A in the digraph built at R and those of R in the digraph built at A. Reversing twice recovers the original occurrence, including its address. A digraph built at A has exactly one real occurrence of A itself. If two different paths from R reach A, no injection into that single occurrence can preserve both occurrences as real copies of A.

For adjacent R and A, the physical bond is a bridge exactly when A has a unique real occurrence in the digraph built at R. Removing a bridge disconnects its endpoints. A bond on a cycle instead provides an alternate simple path and hence a second real occurrence. This criterion concerns the multiplicity at the neighboring atom. Equivalence of complete ligand keys requires further conditions. [Kernel theorems](../../../../TetraStereo/Engine/RingPathReversal.lean)

Blue Book P-92.5.2.2 example 3 assigns auxiliary descriptors on the constructed digraph. The published alcohol assignment fixes the first row of the first table. The C-3 and C-11 auxiliary readings are predictions of explicit procedures. The primary source does not supply those path-specific letters. [Blue Book, P-92.5.2.2](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.5.2.2) · [Existing source and implementation comparison](../../../../docs/ring-evaluator.md)
