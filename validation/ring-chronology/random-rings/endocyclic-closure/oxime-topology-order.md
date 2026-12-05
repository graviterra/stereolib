# Imine-rooted priority at the opposite tetrahedral carbon

Consider a cyclic oxime with two matching ring arms meeting at a tetrahedral carbon bearing a hydrocarbon pendant and hydrogen. Start at the imine carbon and follow either arm to the tetrahedron. Seen from this cut, one branch goes back toward the real imine carbon. The other closes on a duplicate of that same carbon. The first carbon has a nitrogen child. The duplicate has no children. This difference breaks the arm tie in the imine-rooted comparison.

Let *k* be the number of methylenes on each arm and *t* the number before the pendant's first methyl, methine or quaternary carbon. For the displayed branch inventories the following orders run from highest to lowest priority.

| Pendant | Length | Imine-rooted donor order |
|---|---|---|
| Methyl tip | *t* < *k* | Real arm, closure arm, pendant, H |
| Methine or quaternary tip | *t* < *k* | Pendant, real arm, closure arm, H |
| Any of the three tips | *t* ≥ *k* | Real arm, pendant, closure arm, H |

At equal depth the real imine carbon's first child has atomic number 7. The pendant's first child has atomic number 6 or 1, and the closure carbon has an empty child list. When the pendant continues farther, its methylene carbon also has represented children. Removing the extra nitrogen copy therefore preserves the strict order in all three rows.

## What Lean establishes

- [RingProjectedComponentTotal](../../RingProjectedComponentTotal.lean) proves that an incidence path of length at most the atom count has enough fuel to compile every side. This applies to every copy projection of the generated tree in the absence of localized mancude edges. It accounts for the back component growing as the cut moves.
- [CyclicOximeImineProjection](../../CyclicOximeImineProjection.lean) derives the first cut from the raw bonds C–C, C–C and C=N at the imine carbon. Entering either named carbon branch leaves terminal labels N,N,C or N,C according to the copy policy.
- [CyclicOximeFourSides](../../CyclicOximeFourSides.lean) proves that an admitted core and the specified local branch topologies in every projection force the public invariant donor ranker to succeed with the listed order. Its premises include the carbon site's physical neighbors and the path-length bound. It requires no successful key read or priority comparison.
- [CyclicOximeTopologyOrder](../../CyclicOximeTopologyOrder.lean) constructs those witnesses for a nominated path and singleton C=N core by inspecting both projected trees. [CyclicOximeTopologyCoupling](../../CyclicOximeTopologyCoupling.lean) uses the resulting orders in both directions, together with the raw return orientation and ring-arm exchange. When its certificate succeeds, every assigned geometry satisfies the equivalence “seqCis if and only if R” exactly when *t* < *k*.

The molecular replay covers the transition on both sides of equality, both traversal directions and both copy policies for rings of sizes 4 through 16 in steps of two. It also asks the checker to certify the two arms with their roles interchanged. [Replay source](../../CyclicOximeTopologyReplay.lean)

## Remaining obligation

The descriptor-coupling certificate still requires frame admission, and the frontier reader checks the two projected topologies on each graph. The raw first-cut theorem supplies the imine endpoint. A family-wide theorem must also carry the two arms to the tetrahedron and construct the pendant and hydrogen witnesses directly from the molecular bond specification. Fused rings, additional stereogenic cores and localized mancude systems can change these premises. Universal IUPAC ring completeness remains open.
