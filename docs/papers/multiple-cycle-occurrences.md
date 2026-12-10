# Which occurrences on one ring arm recover a bicyclic molecule?

In (−)-borneol, choose the carbon bearing OH as focus and follow its bond to the adjacent methylene. This one arm of the opened bicyclic structure contains a constitutionally readable occurrence of both other stereogenic carbons. One of them appears twice and gives **R** at both occurrences, although its descriptor in the intact molecule is **S**. The physical hand is recovered in either case once the local priorities are known. In a substituted spiro[3.3]heptane, the analogous procedure at the spiro atom can entirely miss a stereogenic carbon. The distinction has a graph test.

## From atom indices to occurrences

Work with a connected, saturated single-bond molecular graph, specified atom correspondence, explicit hydrogen slots, and a set $S$ of tetrahedral carbon hands to be recovered. Only these bits vary. Fix a neighbour order at each designated carbon. Our worked graphs are neutral, unlabelled and contain carbon rings. Their noncarbon atoms are H, O, F or Cl. We consider local configurations on a graph, without making a claim that every combination of hand bits has a realizable geometry.

Use this explicit convention for the opened digraph. From the focus $f$ extend a path one neighbouring atom at a time, excluding immediate backtracking. If the next physical atom already occurs on **this path**, add its duplicate and terminate that branch. The duplicate of a saturated carbon carries three zero placeholders. A real occurrence is identified by its entire path from $f$. At a real tetrahedral occurrence, the incoming ligand and the outward branches (including any terminal duplicates) map individually to the four physical neighbour slots. For its auxiliary letter, reroot the **already opened** tree at this occurrence. Do not open a new copy of the original molecule at the donor. Retain only letters for which all four ligands rank strictly by constitution in that opened tree. In the controls below atomic-number sphere comparisons suffice without Rule 1b, isotopes or auxiliary-on-auxiliary comparisons.

This convention implements the path-by-path opening of saturated cycles described in [Blue Book P-92.1.4.3](https://iupac.qmul.ac.uk/BlueBook/P9.html#92010403). In particular, an internal cycle closes on its first encountered atom on that path, which need not be the original focus. In a bridged graph the same physical atom can be real on several distinct paths. The [Blue Book's Rule 4b example 3](https://iupac.qmul.ac.uk/BlueBook/P9.html#92050202) explicitly distinguishes an auxiliary label on the focus digraph from a physical site's usual descriptor. Our replay checks both conventions against published examples below. Those comparisons do not establish external approval for this new record or verify a general polycyclic CIP implementation. In particular, a program that stops after Rule 1a decides the focus need not generate these auxiliaries at all.

## Two checkable tests

**1. Which physical sites are reachable?** Fix a directed arm beginning $f\to b$. The real physical vertices reached on that arm are **exactly the component of $b$ in $G-f$**. Indeed, deleting the initial $f$ from a real occurrence leaves a path in this component. Conversely any reachable vertex has a simple path from $b$ avoiding $f$. Prefixing $f$ gives a real occurrence in the specified arm. The proof also applies to independently stereogenic pendant atoms. In a two-vertex-connected ring core, deleting any focus leaves the rest of that core connected. Thus an arm starting along a core bond reaches all other core sites, including in fused and bridged cores. At an articulation such as a spiro atom, different arms can lead into different components. Reachability alone says nothing about ligand priority.

**2. Is a reached occurrence informative?** For each designated site $v\ne f$, find a real occurrence on the arm whose four rooted ligand keys differ. For example, compare their ordered atomic-number spheres until the four rankings separate. Given path $p$ ending at $v$, let $c_p$ be the R-bit for hand zero after transporting the physical frame into this priority order. Then its actual R-bit is

$$L_p=h_v\oplus c_p.$$

Flipping $h_v$ interchanges R and S while the priority order is fixed by constitution. The formula now follows for either hand. Two observations ending at the same atom impose the consistency condition $L_p\oplus c_p=L_q\oplus c_q$. They do not provide two independent hands, and they need not agree as uncorrected letters.

**Exact inverse for strict readings.** Retain any fixed set of these path-addressed strict letters, plus the focus's ordinary descriptor if its four priorities are also constitutionally strict. For an internally consistent record exactly $2^u$ indexed hand assignments survive, where $u$ is the number of designated physical sites not covered by any retained observation (count the strict focus as covered). The equations determine one independent bit per covered site and leave every uncovered bit free. Wrong alphabet or inconsistent repeats make the record unattainable. If $u=0$, one obtains the complete configuration in the given numbering. If physical constraints exclude some abstract assignments, this still proves uniqueness whenever it returns one. If the focus lacks a strict constitutional ranking, the strict donor equations still apply, but the $2^u$ formula is for those equations alone. The [single-cycle absent-focus reflection argument](one-arm-ring-certificate.md) does not follow from component connectivity in an arbitrary polycycle.

The same proof covers several chosen arms. If every component of $G-f$ that contains a desired hand admits an entering arm with a strict occurrence of every desired site in that component, one such arm per component is sufficient and necessary for complete indexed recovery by these readings. In general the exact test is coverage by strict occurrences, not the count of bonds or rings.

## (−)-Borneol gives a positive bridged example

[PubChem CID 1201518](https://pubchem.ncbi.nlm.nih.gov/compound/1201518) reports (1S,2R,4S)-1,7,7-trimethylbicyclo[2.2.1]heptan-2-ol. Use its isomeric SMILES `C[C@]12CC[C@H](C1(C)C)C[C@H]2O`. The following are **zero-based SMILES atom indices**, distinct from the chemical locants. Added hydrogens follow the heavy atoms in RDKit order. Atom 9 is the alcohol-bearing carbon (chemical C2); atoms 1 and 4 are the two substituted bridgeheads (chemical C1 and C4).

| Occurrence path from the focus | Physical atom | Physical neighbours in descending occurrence priority | Letter |
|---|---:|---|:---:|
| 9 (ordinary focus) | 9 | 10, 1, 8, H | R |
| 9–8–4 | 4 | 5, 8, 3, H | S |
| 9–8–4–3–2–1 | 1 | 5, 2, 0, 9 | R |
| 9–8–4–5–1 | 1 | 5, 2, 0, 9 | R |

The two paths reaching atom 1 use different incoming bonds. For both, the bond back to physical atom 9 appears as a terminal duplicate rather than a fresh copy of the alcohol. This contributes to the change from the intact atom's S to the occurrence's R. The focus and either one of the last two rows, together with the row for atom 4, suffice. The second observation of atom 1 is a consistency check. All eight formal assignments of the three hand bits give eight different in-order records. This count does not assert eight experimentally isolable bornanols.

## Choosing an arm in decalin

[Decalin](https://pubchem.ncbi.nlm.nih.gov/compound/Decalin) gives a fused-ring control for the distinction between reaching a carbon and reading its hand. Use `C1CC[C@H]2CCCC[C@H]2C1` and vary the two tetrahedral tags. Both junction atoms (3 and 8) lie in a two-vertex-connected core. With focus 3 the shared fusion bond 3→8 reaches the second junction immediately. But the two four-methylene routes away from that occurrence are constitutionally identical in the opened tree. It supplies no strict letter. The perimeter arm 3→2 reaches that same junction on path 3–2–1–0–9–8 with four strictly ranked ligands. Opening the ring along a different path changes what can be read at the same physical site.

Here the ordinary focus is itself pseudoasymmetric, outside the strict-focus theorem. Direct evaluation on the intact molecules gives an additional finite result. Write tags at 3 and 8 in that order. For `@,@`, `@,@@`, `@@,@` and `@@,@@`, the pairs *(ordinary focus, perimeter donor)* are respectively **(s,S), (r,R), (r,S), (s,R)**. Thus this choice of arm plus the ordinary focus letter identifies even the indexed input. On the direct arm the lowercase focus alone distinguishes the two relative configurations; it does not determine both indexed tags. This example neither requires nor proves a general pseudoasymmetric-focus theorem for polycycles.

## An independently stereogenic pendant and a spiro obstruction

On the synthetic constitution `Cl[C@H]1[C@H]([C@H](F)C)CCC1`, choose focus 1 and the arm through 2. The strict readings on paths 1, 1–2 and 1–2–3 are respectively R, S and R. Atom 3 lies *outside* the cycle and carries an independent hand. All eight formal assignments give distinct records; the pendant is neither skipped nor treated as constitutionally achiral.

In `[C@]12([C@H](F)CC1)[C@H](Cl)CC2` the decorated spiro[3.3]heptane has stereogenic sites at the spiro carbon 0, the fluorinated carbon 1 and the chlorinated carbon 5. Focus 0 ranks its four ligands strictly (neighbours 5, 1, 8, 4 in descending priority). The 0→1 arm reads the fluorinated centre but cannot reach 5: a path to 5 would revisit 0 and end at its duplicate. Keeping the first two hands and reversing only the hand at 5 leaves the entire specified record **S, R** unchanged. The intact molecules have opposite R/S at their unique chlorinated centre, so they are inequivalent. Across the eight formal inputs there are four records, each with exactly two indexed preimages. A second arm entering the chlorinated ring supplies the missing hand.

## What was independently checked

Run [the focused replay](../../validation/ring-chronology/check_multiple_cycle_occurrences.py) with RDKit and assertions enabled. It constructs the complete atom-mapped expansion, calculates ordered subtree keys and transports neighbour parity. It also builds the expanded acyclic graph explicitly in RDKit, assigns its stereochemistry to match the physical slots and checks every strict occurrence letter with RDKit's independent CIP labeller. The original molecules are labelled separately. This verifies an opened-graph calculation; these letters were not read from a hidden trace of the intact RDKit assignment.

Two published controls check specific features of the convention. For [P-92.2.1.3 example 2](https://iupac.qmul.ac.uk/BlueBook/P9.html#92020103), (S)-cyclobutyl(cyclopropyl)methanol, the two pendant rings close at their separate entry atoms. The cyclobutyl ligand outranks cyclopropyl and the focus reads S. For the hexachlorocyclohexane of [P-92.5.2.2 example 3](https://iupac.qmul.ac.uk/BlueBook/P9.html#92050202), the six intact letters are RRRRSS and the C6 occurrence reached directly from C1 reads auxiliary R, with Cl above C1 above C5 above H. RDKit 2025.09.6 passed both controls, all four decalin hand assignments and all 24 formal hand assignments on the other three worked constitutions.

The sufficient criterion does not decide what to recover from constitutionally tied donor occurrences. It also makes no claims about aromatic or multiple bonds, axial stereochemistry, conformation, knotting, or the contents of an ordinary systematic name.
