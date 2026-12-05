# What a named cycloalkene tells us about returning carbon copies

The drawing and Z name for ring-cis 1-decylcyclooct-1-ene constrain how the substituted alkene carbon ranks its ligands. At the H-bearing end, ring carbon outranks H immediately. The published assignment therefore requires the ring to outrank decyl at the substituted end. Rule 1a can in principle tie and leave that decision to a later rule, so the weakest inference is that the complete Rule 1a ring key ranks at least as high as decyl. [Holland et al., example 15, pp. 72–73](https://data.epo.org/publication-server/rest/v1.2/publication-dates/2025-03-26/patents/EP4466250NWB1/document.pdf#page=72) · [Drawing and parser audit](published-alkyl.md)

## What transfers to octyl

Decyl and octyl tie through sphere VIII when compared directly as pendant ligands. In sphere IX the octyl terminal carbon presents three H atoms, while decyl presents C,H,H. Decyl therefore strictly outranks octyl. If the ring key stays equal or increases when replacing decyl by octyl, a ring at least as senior as decyl must strictly outrank octyl at Rule 1a. On the same ring-cis face that gives Z. This argument permits any return construction satisfying the ring-key bound. The proof uses the production comparator on full sparse rational atomic-number tables. [Transfer and sharp bounds](../../../../TetraStereo/Engine/RingAlkenePriorityTransfer.lean)

For an arbitrary fixed return profile and a straight reference of length L, a weak lower bound at L forces a strict ring win for exactly the shorter straight probes. To see why this is sharp, set the unknown profile equal to the reference. It ties at L and loses to each longer straight chain. This countermodel gives the limit of the inference from a comparison bound alone. Chemical restrictions on possible return profiles can imply more. The molecular replay independently compares the full production keys on chain lengths 1–12 and on a 7-methyloctyl branch. Within each of the three implemented constructions, the ring table is exactly equal to its decyl counterpart in every test. The branched probe outranks decyl at sphere VIII and gives E for the ring-cis face under all three constructions. [Molecular replay](../../RingPriorityTransfer.lean)

## Which copies must survive

At a fresh return to the opposite, H-bearing carbon, the available children are a copy of the starting carbon for ring closure, a second copy for the double bond, and H. Suppose an alternative can retain any subset of those three, inserts zero for each absent child, and otherwise preserves earlier spheres. Allow arbitrary rows after this return. Lean proves the following table for any ring with k methylenes between the alkene carbons. The columns use **pendant carbon counts**. Each entry names the senior ligand.

| Carbon copies retained at return | Chain length at most k | Length k + 1 | Length at least k + 2 |
|---|---|---|---|
| Zero | Ring | Chain | Chain |
| One | Ring | Ring | Chain |
| Two | Ring | Ring | Ring |

The two probes at k + 1 and k + 2 recover the exact carbon-copy count. Any single probe gives only two outcomes. Two prunings give identical answers on **every** straight chain exactly when they retain the same number of carbon copies. This statement allows their hydrogen retention and all subsequent rows to differ. For cyclooctene, k = 6. Heptyl detects the presence of a first carbon copy, and octyl detects a second. Decyl makes the same second-copy test as octyl. Its reported Z thus requires both carbon copies throughout this pruning model. The drawing alone cannot adjudicate a different construction that adds, replaces, or reweights an occurrence. [Kernel proofs](../../../../TetraStereo/Engine/RingAlkenePriorityTransfer.lean)

There are two distinct sphere measurements here. Ring versus decyl and ring versus octyl resolve at sphere VIII for a fresh root. Decyl versus octyl resolves at sphere IX. The second comparison allows the published decyl observation to constrain octyl even when the exact ring key is unknown. Checkpoint and molecular results (private checkpoint; not distributed)
