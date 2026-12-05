# Relative configuration across both ends of a ring alkene

In the mixed-ring fixture 76190, hold the tetrahedral hands at atoms 3 and 5 fixed. Allow atoms 2, 6 and 9 to retain their recorded hands or invert together. Either end of the central double bond can exchange its senior ligand. The two exchanges occur together, so both allowed configurations give **E**. Combining the separately attainable endpoint choices would also report Z. Atom numbers are zero-based. [Replay](../../RelativeOrdered.lean)

## Why the comparison reduces to binary relations

Take two arms whose tetrahedral donor positions are already aligned in priority order. Let L and R be their reference hands and let x and y be the hands at the next position. The arms tie at this position when x agrees with L exactly as y agrees with R. Encoding hands as bits gives the equivalent condition x XOR y = L XOR R. Once the relation of the two reference hands is chosen, each tied position adds one relation. The first difference favors the arm with the like pair and survives reflection. If every position ties, equal reference hands give a complete tie. Opposed reference hands let Rule 5 distinguish the two arms, and the winner exchanges on reflection.

For n aligned positions after the references, this yields exactly 4n+3 branches before feasibility checks. This counts alternatives at one endpoint. Branches from opposite ends can contain constraints on the same donor. The solver joins their constraints with the specified relative hands and retains the bond outcome exactly when one assignment satisfies them all. Inconsistent observations yield an empty set. A feasible complete tie contributes an unassigned outcome. The coordinate theorem verifies each supported end against the existing evaluator on the geometry and its reflection whenever the model realizes the ordered donor frames. [Lean definitions and proofs](../../../../TetraStereo/Engine/RingRelativeOrdered.lean)

## Molecular check

Five archived graph families contributed 72 coordinate tables. The replay fixes the measured planar pairing, reads tetrahedral hands in written neighbor order, removes conformers and enumerates permitted donor inversions in RDKit 2025.09.6. Before testing partial observations, it checks the original assignment and the all-inverted assignment against the archived Jmol readings. The first table in each family exercises every partition of its donors together with one fixed reference. The remaining tables exercise representative groupings. The Lean replay constructs a bond plan from each graph and compares the whole set of allowed outcomes. [RDKit enumerator](../../check_relative_ordered.py) · [Lean replay](../../RelativeOrdered.lean)

All 646 sets agreed. Of those, 144 were singletons and 83 admitted all five recorded outcomes, E, Z, e, z and an unassigned bond. Taking the two endpoint choices independently introduced impossible outcomes on 165 specifications.

The theorem covers arbitrary finite lengths after the planner establishes an aligned, equal-length sequence of binary R/S donors. independent review highlighted that prerequisite in reviewing the argument. General nested or unordered donor trees, the choice of root on a ring return, and the geometric realizability of every abstract sign assignment remain open here.
