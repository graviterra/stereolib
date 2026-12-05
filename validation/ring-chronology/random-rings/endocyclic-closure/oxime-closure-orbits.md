# Why the two-chord oxime has a common reading under constitutional symmetry

On the saved 25-atom two-chord oxime, a choice of Rule 1b distance origin based on the rooted constitution must give the same answer at all eight disputed paths if it is invariant under relabelling that constitution. Three explicit exchanges suffice. The new reader discovers the exchanges from atoms and bonds, finds a disputed path, and tests both possible distance origins on its orbit. On the saved coordinates it assigns seqTrans to the imine and S to the opposite methine. On reflection it assigns seqCis and R. RDKit gives the same two reports. [Saved input and reference labels](oxime-multijunction.jsonl) · [Molecular test](../../CyclicOximeClosureOrbits.lean)

One disputed address is the path 0–1–2–6–7–8–9–10–11 from the imine carbon. The following exchanges map that address onto each of the other seven through combinations of at most three exchanges. All unlisted atoms are fixed by the respective exchange.

| Exchange | Heavy atoms interchanged | Attached hydrogens interchanged |
| --- | --- | --- |
| Imine arms | 1 ↔ 3 | 12 ↔ 15 and 13 ↔ 16 |
| First pendant pair | 7 ↔ 11 | 19 ↔ 24 |
| Second pendant pair | 8 ↔ 10 | 20 ↔ 23 |

Both imine endpoints stay fixed. The molecular test checks atom records, all undirected bond orders, the complete set of disputed paths in each copy projection, and transport of both four-ray priority orders under each exchange. Only the *choice of distance origin* is transported. Each auxiliary hand is read from its own coordinates. Swapping only the imine arms leaves four independent choices on that arm. The two pendant exchanges supply the additional constraints. Orbit and frame replay (private checkpoint; not distributed)

Lean proves that a metric policy factors through the equivalence classes of rooted paths precisely when it respects each generating exchange. On one orbit it is therefore constant. The molecular reader withholds a result at any disputed occurrence outside its witnessed orbit. On a valid witnessed orbit it checks both metric values, both imine-copy projections and each geometry with its mirror. Its necessary-and-sufficient condition quantifies over every covariant policy on the tested paths. [Proof and automatic reader](../../../../TetraStereo/Engine/RingOximeClosureOrbits.lean)

Rule 1b uses the distance of the represented real atom from the root. The inference here assumes that the choice between the two implemented distance origins uses the marked constitution and is invariant under its automorphisms. This is a scoped resolution of the earlier 256-pair counterexample. It leaves open which origin to use when different constitutional orbits give different descriptors. The automatic witness search covers exchanges of two heavy atoms together with attached hydrogens. The explicit reader also accepts supplied and verified involutions. The existing independent-choice query retains its earlier refusal. [IUPAC P-92.1.3.1 and P-92.1.4](https://iupac.qmul.ac.uk/BlueBook/P9.html) · [Earlier independent-choice counterexample](oxime-closure-exact.md)
