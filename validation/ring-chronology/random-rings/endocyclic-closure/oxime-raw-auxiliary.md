# Deriving the opposite carbon's priority order from written bonds

In a cyclic oxime with two equal methylene arms, a single circuit through the physical bond table determines the four imine-rooted priorities at the opposite CH. The input specifies the C=N bond, both simple methylene arms, the donor hydrogen and a pendant beginning at that CH. The proof builds the projected occurrence tree and its four cut branches internally. An occurrence-tree read, a successful ranking and an assigned stereochemical frame are all consequences or subsequent uses of the construction, depending on the endpoint.

| Pendant relative to one ring arm | First nonmethylene pendant carbon | Highest to lowest at the CH, viewed from the imine |
|---|---|---|
| Shorter methylene stem | Methyl | Real arm, closure arm, pendant, H |
| Shorter methylene stem | Methine or quaternary | Pendant, real arm, closure arm, H |
| Equal or longer methylene stem | Any of the three | Real arm, pendant, closure arm, H |

The real arm returns along the entering cut to the imine carbon, where a nitrogen child survives either allowed treatment of the C=N copy. The closure arm reaches a duplicate of that same carbon with an empty child list. The proof uses only the first child labels at the pendant tip. Descendants of those children can form another ring.

## Proof and scope

[RingPendantInventory](../../RingPendantInventory.lean) follows a fresh methylene path of arbitrary length, including length zero, and derives the tip labels from the incoming single bond and the remaining written bonds. A tip child can itself be a duplicate. A tip must be fresh for this argument because the calculation expands it. The incoming history matters individually for each traversal.

[CyclicOximeRawAuxiliary.raw_order](../../CyclicOximeRawAuxiliary.lean) constructs the incoming cut, the closing arm, the pendant and the singleton hydrogen from raw graph hypotheses. It proves success of the public invariant donor ranker for the nominated traversal. Hypotheses include an admissible graph, a C=N double bond, no localized mancude edges, the four physical donor neighbors, a path within the atom-count bound and the explicit local bond and freshness conditions in `Bonds`. No global acyclicity of the pendant is required.

[The bond reader](../../CyclicOximeRawAuxiliaryReader.lean) recovers both arms and the pendant tip from a nominated axis and traversal direction. Its executable proof checks atoms and bonds. It never generates a projected tree or reads a branch key. [The descriptor prediction](../../CyclicOximeBondPrediction.lean) combines both directed orders with the reciprocal return comparison and the physical ring-arm exchange. It produces a prediction before calling the frame evaluator. For every geometry the public evaluator assigns, seqCis pairs with R exactly when the pendant methylene count is strictly less than the count on one ring arm.

A cyclic pendant tests the distinction between an auxiliary order and an assigned descriptor. The existing public oxime frame admits acyclic alkyl shapes. On a graph outside that domain the auxiliary theorem still proves an actual order. A prediction about every assigned geometry alone would establish no descriptor there. Extending that frame domain requires accounting for the remaining stereochemical contributions on the added ring.

[Renumbered molecular replay](../../CyclicOximeRawAuxiliaryReplay.lean) · [Explicit two-ring witness](../../CyclicOximeSecondRingWitness.lean) · [Preceding projected-topology theorem](oxime-topology-order.md)
