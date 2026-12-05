# Tetrahedral ligand order at the carbon opposite C=N

Call the two ring carbons A and B, the pendant carbon P and the hydrogen H. Suppose a permutation of physical atom IDs fixes the tetrahedral carbon and exchanges A with B. It must preserve atom records, including isotope, and the multiset of neighbors and bond orders at every atom. When the two ring arms tie by this symmetry, one comparison determines the two final ligand lists.

| Constitutional comparison | Face preferring A over B | Face preferring B over A |
| --- | --- | --- |
| A outranks P | A, B, P, H | B, A, P, H |
| P outranks A | P, A, B, H | P, B, A, H |
| A ties P | No order | No order |

The table describes the production atom-order routine with its nominated arm tiebreak. Its hypotheses include an admitted, valence-correct written graph, defined isolated-axis labels, and four distinct specified neighbors. The strict rows put the pendant at zero-based position 0 or 2. Moving it between those positions crosses two ligands and preserves permutation parity. Thus a descriptor-pair proof on an assigned frame can use the table without computing which of those two rows applies.

## Proof and molecular evidence

* [Exchange of constitutional keys](../../RingLigandExchange.lean) transports child inventories, ring-duplicate origins, and isotope masses through the full compiler. Reversing the source and target of a bond record preserves its incidence in the proof. [Physical reflection checker](../../RingLigandReflection.lean) pairs corresponding methylenes, matches their terminal hydrogen records including isotopes, and verifies the exchange against the written molecule. Every site outside the finite set inspected is an isolated fixed point.
* [Atom-order law](../../RingAtomOrderLaw.lean) proves both acceptance and refusal for the actual permutation search. [Raw classifier](../../CyclicOximeAtomOrder.lean) proves that all four complete keys exist. Its classification procedure uses the physical exchange as evidence for the arm tie and reads one arm and the pendant to return the two lists.
* [Descriptor-pair theorem](../../CyclicOximeReflectionCoupling.lean) uses the [bond-derived return](oxime-circuit-bonds.md) to orient A and B. In each certified frame, on every assigned geometry, seqCis accompanies R exactly when the pendant has fewer methylenes than either ring arm. The proof obtains the final positional parity from the raw exchange without replaying any final key comparisons after frame admission. The frame implementation itself computes ranks as part of admission.
* [Isotope and cage replay](../../CyclicOximeAtomOrderReplay.lean) tests a carbon-13 atom or a deuterium on just one arm, then at corresponding sites on both arms. One-sided edits leave the Rule 1a and 1b comparisons tied, with the heavier arm winning at Rule 2. Matched labels restore the tie. The bridgehead CH in quinuclidine gives a physical three-carbon tie. Labelling its third bridge tests both orders of the other two nominated arms. That control measures the ranker's tiebreak behavior. [Coupled oxime replay](../../CyclicOximeReflectionReplay.lean)

The raw theorem applies at arbitrary ring size whenever the stated exchange exists. The current checker verifies an explicit exchange on each input. A ring-wide proof that constructs the two **imine-rooted auxiliary rankings** from a chemical specification remains open. A failure to find this particular exchange also leaves the general CIP comparison unresolved by this theorem. [Earlier methylene threshold](oxime-stem-prediction.md)
