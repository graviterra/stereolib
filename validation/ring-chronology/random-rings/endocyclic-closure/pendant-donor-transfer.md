# A pendant substitution reverses a shared donor’s priority

A six-membered ring carries an exocyclic double bond at atom 0. The opposite ring atom, 2, bears hydrogen and a tether leading to a branched substituent. On the far end of the double bond, atom 1 bears hydrogen and X. Replace X = methyl with X = fluorine. Looking outward from atom 0, both ring ligands retain their complete constitutional keys under this substitution. Looking back from donor 2 along the same occurrence tree, one ray reaches the changed substituent through atom 0. Its priority relative to the tether can reverse. [Molecules and proofs](../../PendantDonorTransfer.lean)

The table shows which of these two rays ranks first. Each entry applies to both paths from 0 to 2. The remaining two rays keep their positions. Both axes have just one double bond, so these are all copy choices for that bond.

| Tether fork | Treatment of double-bond copies | X = methyl | X = fluorine |
| --- | --- | --- | --- |
| Neutral, quaternary carbon | Retain | Tether | Incoming ring path |
| Neutral, quaternary carbon | Suppress | Tether | Tether |
| Trivalent carbon cation | Retain | Incoming ring path | Incoming ring path |
| Trivalent carbon cation | Suppress | Tether | Incoming ring path |

The neutral and charged pairs have different tether substituents. Within each pair, the sole chemical edit is methyl to fluorine. Atom numbering and incident order agree throughout the ring. The graph generator writes the changing atom last before expanding hydrogens. This preserves the identities of all four rays at the donor.

The Lean theorem `no_key_only_order` rules out a function of the two outward keys that recovers the production donor order on every admitted raw graph, even with the copy choice and donor occurrence fixed in advance. The neutral pair alone witnesses the failure with copies retained. For every common coordinate assignment, the theorem `hand_swap` transfers the transposition into the opposite auxiliary hand whenever the donor volume has a sign. Both assignments give an undefined hand for a degenerate frame. The proofs concern the local donor ranking. Selection of an IUPAC copy convention and assignment of a whole-molecule descriptor remain separate questions. [Constitutional transfer certificate](fragment-transfer.md) · [Donor order and hand proofs](../../PendantDonorTransfer.lean)
