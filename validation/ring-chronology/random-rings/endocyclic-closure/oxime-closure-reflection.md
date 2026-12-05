# Mirror images of cyclic oximes with multiple ring closures

The Lean theorem `configuration_mirror` covers every raw molecule, queried endpoint pair and rational coordinate table passed to the compiled multi-orbit oxime reader. Reflecting every point by `(x,y,z) ↦ (−x,y,z)` preserves refusal. On success it keeps the reported atom index, reverses R/S, preserves ordinary E/Z and exchanges seqCis and seqTrans. Graph preparation and the underlying closure-policy and geometry checks still determine which molecules receive assignments. [Lean proof](../../../../TetraStereo/Engine/RingOximeClosureReflection.lean)

The comparison already reads the arm trees in both geometries. Reflection exchanges the order of those two readings in every view and hence under consensus over the admitted policies. For a successful like-pair comparison, the two nonzero scores are equal. For a successful fixed-pair comparison, they are opposites. The imine-side measurement is preserved in both cases. At the reported methine, reflection negates every oriented volume and carries the face-consistency check to the opposite hand. Applying reflection twice recovers the input, so transporting every success also proves that failures coincide.

The executable `mirrorPair?` uses one evaluation of a prepared reader. Lean proves it returns exactly what evaluating both coordinate tables would return. The only joint output equal to its own reflected reading is refusal. In particular a table lying entirely in the plane x = 0 must yield refusal because reflection fixes every coordinate.

| Saved geometry | Original bond and methine | Reflected bond and methine |
| --- | --- | --- |
| Two chords | seqTrans, S | seqCis, R |
| Two bridges | Z, S | Z, R |

The replay compares both predicted reports against the stored labels and evaluates the reflected coordinates independently. It also checks coplanar and empty coordinate tables for each graph. The theorem concerns the implemented reader. Establishing assignment on arbitrary ring constitutions and validating the distance-origin policies against the normative sources remain separate obligations. [Replay source](../../../../validation/ring-chronology/CyclicOximeReflectionLaw.lean) · Reproduction package (private checkpoint; not distributed)
