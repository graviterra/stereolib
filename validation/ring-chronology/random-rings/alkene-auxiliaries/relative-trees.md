# Relative stereo at dependent ring donors

In the saved two-methine example, the central alkene can switch from a tie to Z or E when one methine's orientation changes. Each methine has two sec-butyl branches. Across all 128 complete physical sign assignments on this graph, flipping either methine changes the central result exactly when the hands at atoms 9 and 13 differ **and** the hands at atoms 17 and 21 differ. These signs use the written neighbor orders. The other tetrahedral carbon and the alkene pairing are held fixed during each flip. [Independent replay](../../check_relative_trees.py)

Four archived reflected geometries isolate the two methine hands. The table uses seed 89332 as the reference and zero-based atom numbers. Every other recorded hand and the planar pairing are common to the four rows.

| Inverted relative to 89332 | Archived seed | Central C=C |
|---|---:|---|
| Neither | 89332 | Unassigned |
| Atom 7 | 89334 | Z |
| Atom 8 | 89333 | E |
| Both | 89335 | Unassigned |

If 7 and 8 can only invert together from the first row, the bond stays unassigned. If exactly one is inverted, the feasible labels are E and Z. Lean calculates both sets from their respective relative-hand constraints. The archived Jmol readings and RDKit's CIP labeler with the corresponding four-neighbor tags agree on every row. [Molecular replay](../../RelativeTrees.lean) · [Archived coordinates and Jmol readings](donor-panels.jsonl)

## What Lean proves

The compiled donor trees supply a finite set of physical neighbor quartets. A dependent site's child comparisons can change its local priority order or leave a tie. Every order the evaluator can select uses the same quartet at that site. Its measured hand in a canonical order therefore suffices for every visit, with the appropriate permutation parity. The support includes quartets needed on any of those branches. [Frame-basis proof](../../../../TetraStereo/Engine/RingDonorFrameBasis.lean)

A relative observation equates or opposes two signed quartets. The written-order parity theorem connects that relation to the hands measured on the two input quartets. An observation against the common reference pins an absolute hand. The solver checks every constraint, including constraints on quartets outside the target's support. It enumerates the two orientations of each unpinned component that reaches the support. Both ends share the assignment. For each assignment the existing evaluator ranks the full trees again, including dependent attachments and tied siblings, and computes the reflected priorities needed for descriptor casing.

The theorem `outcomes_exact` proves that membership is equivalent to a complete sign assignment satisfying all observations and yielding that result. The cost can grow exponentially with the number of free components. The separate `molecular_completion` theorem connects this calculation to the public raw-coordinate evaluator for every successfully prepared bond plan with a measured frame table, matching coordinate count and realized nondegenerate donor quartets. It covers ordinary plans, shared donors and coupled ends with arbitrary compiled tree depth. There is an explicit distinction between contradictory observations, an unavailable comparison, and a feasible complete tie. [Lean implementation and proofs](../../../../TetraStereo/Engine/RingRelativeTrees.lean)

independent review identified activating a previously tied pseudoasymmetric hub as a critical test and emphasized the distinction between a sign completion and a spatial realization. The theorem establishes the set over sign completions. A particular scaffold can impose additional geometric restrictions.

## Independent controls and the root convention

The 843 specifications include every full sign vector of each graph and partial group observations. The dependent and three-sec-butyl population cases use RDKit 2025.09.6 on explicit tetrahedral tags with the conformers removed and the reference face fixed. They reproduce all archived Jmol bond labels on the original and reflected structures. The dependent case has 128 complete signs and the population case has 512. The tree compiler needs six physical quartets on each. The larger counts include supplied tetrahedral sites outside the comparison.

For the endocyclic graph the 16 archived Jmol results cover every assignment at the fixed planar pairing. Lean agrees with those 16 results and the 52 partial specifications derived from them. RDKit with the stored bond direction differs on eight full assignments. The earlier bond-reversal experiment isolates the dependence on which end supplied the root. This checkpoint extends what can be calculated under the compiled convention. The normative root choice remains unresolved. [Endocyclic orientation experiment](../endocyclic-closure/bond-orientation.md)
