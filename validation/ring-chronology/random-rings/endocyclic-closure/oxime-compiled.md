# Compiling the ring digraph once for every closure policy and pose

The two previously unreported graphs in the six-oxime panel were the 41-atom two-fused pendant and the 44-atom fused-bridged pendant. Each has five independent path classes and 32 admissible distance-origin policies. The stored seed-42 geometry gives Z/S on each, and each mirror gives Z/R. The whole six-graph panel is replayed through the joint bond and methine query. [Six-graph regression](../../CyclicOximeCompiledPanel.lean) · [Earlier orbit census and policy theorem](oxime-closure-classes.md)

The native compiler constructs local and complete constitutional keys at each occurrence, ranks its children by each of those keys, and adds a local stereo frame. Only the frame selection depends on the distance-origin policy. The prepared compiler stores the two ranks on each edge, the rooted address, and both candidate frame results at the node. Selecting a policy materializes the native donor tree. A missing candidate frame or an undefined policy at a disagreement still propagates failure. Geometry enters when the donor tree is read. Lean proves equality with the original arm compiler by induction on the expansion depth, then lifts equality through the two copy projections, all orbit policies and the joint report. The final equality includes refusal on invalid inputs. [Compiler and kernel proofs](../../../../TetraStereo/Engine/RingOximeClosureCompile.lean)

A successful preparation binds the raw molecule and imine endpoints. The resulting reader is proved equivalent to rerunning the original query for **every** coordinate table. The source graphs have unspecified stereochemistry. Each embedding supplies a separately assigned configuration. A second seed tests two ways the output can change on the same constitution, and RDKit independently labels the rounded coordinates.

| Graph | Seed | Original C=N / methine | Mirror C=N / methine |
| --- | ---: | --- | --- |
| Two-fused | 42 | Z / S | Z / R |
| Two-fused | 117 | E / S | E / R |
| Fused-bridged | 42 | Z / S | Z / R |
| Fused-bridged | 117 | Z / R | Z / S |

The same prepared graph evaluates both seeds and both reflections. The replay also rejects an empty coordinate table and checks atom renumbering on the 44-atom graph. [Alternate coordinates](oxime-compiled-conformers.jsonl) · [Pose regression](../../CyclicOximePreparedPoses.lean)

Seven further constitutions place one methyl group at specified sites of the two-chord and two-bridge pendants. Under the fixed generation seed, the two-chord C7 derivative gives ordinary E/R and C8 gives seqTrans/S, reflected to seqCis/R. These are separate saved structures and geometries. The complete molecular replay compares the bond and methine against RDKit on each original and reflection. [Methyl-series coordinates](oxime-methyl-junctions.jsonl) · [Methyl-series regression](../../CyclicOximeMethylJunctions.lean)

The chemistry retains the preceding reader's assumptions, including constitutionally covariant choices between its two Rule 1b distance origins. Compiling the digraph establishes equivalence to that reader for all inputs. The independent software agreement applies to the saved geometries. Checkpoint and replay (private checkpoint; not distributed)
