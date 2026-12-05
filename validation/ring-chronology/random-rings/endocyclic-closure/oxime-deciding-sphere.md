# Which sphere decides a cyclic oxime donor comparison?

At the carbon opposite the imine in an even ring, compare the alkyl pendant separately with each ring arm. Count the ligand attachment as sphere I. Let `t` be the number of methylene groups before the pendant's first methyl, methine or quaternary carbon. Let `k` count the methylene groups before the imine carbon on a ring arm. When both arms have that length and the three compiled occurrence trees have the terminal inventories below, **both comparisons first differ at sphere `min(t,k) + 2`**. The theorem permits arbitrary further branches below the terminal inventories. [Deciding-sphere theorem and threshold](../../CyclicOximeTerminalInventory.lean)

| Local situation | Pendant compared with the closure arm | Pendant compared with the real imine arm |
| --- | --- | --- |
| Pendant ends early at methyl (`t < k`) | Lower | Lower |
| Pendant branches early at methine or quaternary carbon (`t < k`) | Higher | Higher |
| Ring frontier reached first or simultaneously (`k ≤ t`) | Higher | Lower |

The shared carbon attachment ties in sphere I. Each shared methylene adds one tied row with children C,H,H. The production compiler places the continuation at sibling address zero, so extending both paths by one methylene shifts the deciding sphere by one and preserves its order. At a closure duplicate, the carbon itself contributes its usual atomic number in the preceding sphere. Its sparse table then ends. The real imine carbon has a next row headed by nitrogen. A pendant that reaches this comparison therefore falls strictly between the two arms. For an early methine branch the leading carbon still ties, but its second carbon outranks the hydrogen at the second sibling address. [Sparse-layer proof](../../CyclicOximeSparseStem.lean) · [Connection to occurrence compilation](../../CyclicOximeOccurrenceStem.lean)

## Molecular check

The replay follows both paths from the imine carbon to the donor. For each path it checks the two projections that retain or suppress the internal C=N copies. It verifies the identity and provenance of the two occurrences of the imine carbon, checks the unsorted terminal child inventories, and reads the deciding sphere from the actual donor keys. The real carbon has child charges [7,7,6] or [7,6], depending on the projection. The public coupling reader independently supplies the predicted descriptor relationship for each constitution. [Executable replay](../../CyclicOximeFrontierReplay.lean)

In a six-membered ring, n-propyl has `t = k = 2`. Both comparisons reach sphere IV, where the pendant outranks the closure and loses to the real arm. Isopropyl branches at the attachment (`t = 0`), so it outranks both at sphere II. The earlier fixed-geometry replay observes the resulting switch from (1seqTrans,4R) to (1seqCis,4R). [Fixed-geometry controls](coupled-oxime.md)

The kernel proof starts from locally certified occurrence trees and successful component reads. Deriving these paths and inventories from the bonds of **every** admitted raw graph, then deriving both descriptor-order parities from those comparisons, remains open. The molecular replay checks these conditions on individual graphs. [Descriptor parity theorem](oxime-face-exchange.md)
