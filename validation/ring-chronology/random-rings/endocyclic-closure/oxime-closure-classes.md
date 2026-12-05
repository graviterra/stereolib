# Independent Rule 1b distance choices across several path orbits

The two-bridge oxime has eight disputed rooted paths. Exchanging the imine arms pairs these paths, leaving four classes. The sixteen corresponding distance-origin policies fail to give one signed reading. The raw molecule also admits a simultaneous exchange of heavy atoms 7 and 11, 8 and 10, and 12 and 13, together with their attached hydrogens. It fixes both imine arms. This second symmetry leaves two independent classes of four paths. All four policies then reach Rule 4b with signed score +1 on both the original geometry and its mirror, with either imine-copy projection. The imine is Z on both geometries. The opposite methine changes from S to R. [Molecular regression](../../CyclicOximeClassReports.lean) · [Saved coordinates and RDKit labels](oxime-multijunction.jsonl)

The two-cycle oxime supplies a second example. Its four disputed paths form two classes of two. The original geometry gives E/S and its reflection gives E/R. The saved fused-and-bridged pendant on one ring has five independent classes. All 32 policies give a common reading and the original geometry gives Z/S. [Five-class molecular regression](../../CyclicOximeFiveClass.lean)

All three cases use full coordinates in the engine's joint bond and methine query. Replay (private checkpoint; not distributed)

| Graph | Sizes of the path classes | Policies |
| --- | --- | ---: |
| Two fused | 2, 2, 2, 2, 2 | 32 |
| Fused and bridged on separate rings | 2, 2, 2, 2, 2 | 32 |
| Two chords | 8 | 2 |
| Two bridges | 4, 4 | 4 |
| Fused and bridged on the same ring | 2, 2, 2, 2, 2 | 32 |
| Two cycles | 2, 2 | 4 |

The census checks both C=N-copy projections and detects duplicate addresses across classes. When both distance metrics give the same local priority order at an address, that order supplies no evidence for choosing a particular metric at another address. A separate control places an unobserved address between two observed addresses in the same orbit. The search follows the intermediate address and checks that every generator maps each completed class back into itself. [Six-graph census and missing-intermediate control](../../CyclicOximeClassCensus.lean)

For k inhabited, disjoint classes the Lean enumerator produces exactly 2^k distinct policies. Each class is connected by verified exchanges. Closure under the generators ensures that every enumerated policy extends to an invariant policy on all path addresses. Conversely, every invariant policy agrees on the inventoried addresses with an enumerated policy. The raw query succeeds exactly when preparation succeeds and every such policy gives the same paired signed reading. The native comparison separately checks the constitutional tie, each imine-copy projection, the geometry and its reflection. [Kernel-checked implementation and equivalence](../../../../TetraStereo/Engine/RingOximeClosureClasses.lean)

The automatic search proposes heavy-atom bijections, lifts them to the attached hydrogen atoms, and retains involutions preserving the distinguished core, atom records and all bond orders. The theorem applies to the group those involutions generate. Additional automorphisms can remove proposed policies. A refusal under a subgroup can therefore be resolved by a larger verified group, as the two-bridge control demonstrates. The chemical hypothesis is that a choice between the two modelled distance origins respects constitutional symmetry. A unique distance convention for inequivalent orbits remains open. [Preceding single-orbit result](oxime-closure-orbits.md) · [IUPAC Sequence Rule 1b](https://iupac.qmul.ac.uk/BlueBook/P9.html)
