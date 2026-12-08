# One stereochemical distinction shared by an entire ring of double bonds

Start at one carbon chain of a cyclic polyalkene. Follow it to a double bond and leave along the chain on the same side. Repeat at each double bond. In one configuration the walk closes after one lap, leaving a second separate circuit. In the other it returns to the opposite chain and takes two laps to close a single circuit. This distinguishes two configurations even when every alkene has constitutionally equivalent attachments at both ends.

![Two triene diagrams cut open at the same path pair. In the first, A returns to A and B to B. In the second, A returns to B and B to A.](data/alkene-circuits/path-trace.svg)

*Trace the same-side attachments through three C=C bonds. The two ends of each drawing are the same cut through the ring. A and B identify the two chains at that cut. A line crossing in the drawing indicates an exchange of chain numbers.*

## Which molecules does this cover?

The molecule is a closed assembly of *n* alkene bonds. Between consecutive bonds, two internally disjoint, equal-length saturated carbon chains connect the same two alkene carbons. Each chain has at least one interior carbon. Their length can differ from pair to pair. All alkene carbons are distinct. For *n* = 1 the two paths join the ends of the sole double bond. The result classifies the local alkene arrangements up to symmetry of the molecular graph. Additional chirality from a locked conformation and the lifetime of an arrangement are separate physical questions.

The one-bond case includes the compounds **13c** and **13t** isolated by **James A. Marshall and Morris Lewellyn**. In 13c, a same-side walk returns along the same bridge, giving two circuits. In 13t it returns along the other bridge, giving one. Their footnote 8 identified the limitation of ordinary E/Z for equal bridges. The assembly with more than one C=C has a further property. Specifying the frames of any proper subset of the bonds still leaves both circuit counts possible. [Marshall and Lewellyn, *JACS* (1977), footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2)

This family also occurs in experimental chemistry beyond the one-bond case. Wiberg and colleagues reported the diene with two cyclohexylidene units. McMurry and colleagues reported the triene with three, confirmed its structure by single-crystal X-ray diffraction, and explicitly described the series of six-membered rings joined at their 1 and 4 positions. They also reported the four-unit tetraene and its silver complex. OPSIN 2.10.0 parses the three published hydrocarbon names to the graphs obtained from our construction with three-bond paths throughout. These sources establish the skeletons and specific experimental compounds. The coordinates supplied here are separately computed structures with longer paths. [Wiberg et al., diene, *JACS* (1984)](https://doi.org/10.1021/ja00319a047) · [McMurry et al., triene, *JACS* (1986)](https://doi.org/10.1021/ja00271a023) · [McMurry et al., tetraene, *JACS* (1986)](https://doi.org/10.1021/ja00263a032) · [Name-to-graph controls](../../validation/ring-chronology/check_alkene_circuit_parity.py)

## Why exactly two?

Number the chains in each pair 0 and 1, carrying that choice along the length of each chain. Write 0 at an alkene if its same-side matching connects chains with equal numbers, and 1 if it crosses the numbers. After a lap, the starting chain number changes once per crossing. An even number of crossings gives two separate circuits. An odd number gives one.

Swapping the two equal paths in a pair is a bond-preserving permutation of the carbon skeleton. It changes the bits at the two neighboring alkenes. When there is only one alkene, the two changes cancel on that bond. For the converse, compare any two assignments of the same length. Choose a chain order at the start. At each bond there is exactly one choice of order for the next pair that makes the two assignments agree at this bond. The choices close consistently at the starting pair precisely when the two assignments have the same parity. This proves equivalence within each class. No extra molecular symmetry, including reversal or rotation of an equal-length assembly, can merge the classes because it preserves the number of circuits. An independent AI-assisted review derived the parity argument and suggested checking the full carbon-graph automorphism group.

It follows that a single bond inversion changes class, any two inversions preserve class, and leaving any one frame unspecified permits both classes. For a positive number *n* of double bonds, each class contains 2ⁿ⁻¹ indexed frame assignments. Lean checks the statement about closed path exchanges for arbitrary list length, the result of following one chain, and the effect of the missing frame. The identification of the two equal carbon paths with an allowed molecular exchange is the graph argument above. Independently, we enumerated the permutations of actual carbon graphs for one through six alkenes, with both uniform and varying path lengths. Each gave exactly the two predicted orbits. As a control, distinguishing a path by isotope in two out of three unequal-sized rings gave four orbits. [Lean proofs](../../validation/ring-chronology/AlkeneCircuitParity.lean) · [Molecular automorphism replay](../../validation/ring-chronology/check_alkene_circuit_parity.py)

## Read the distinction with ordinary E/Z assignments

Put one ¹³C anywhere on one chain of **each** pair. That chain wins at both of its ends under Sequence Rule 2. The direct path to the label encounters it before the opposite junction. From the competing chain the mark can only be reached past that junction, and constitutionally the two chains agree. Since this comparison is made separately in each pair, positions in the other pairs cannot reverse it.

Now use the labelled chain as number 0 in every pair. A crossing puts the two senior attachments on opposite sides, giving E. A noncrossing gives Z. Thus **an odd number of E assignments reads one circuit and an even number reads two**. Moving a mark to the other chain of its pair reverses the senior attachment at both ends, so changing the isotope sites can change the individual letters while preserving their parity. The minimum number of interior marks needed to rank *every* end strictly by isotope alone is *n*. An unmarked pair still admits its own path exchange. [IUPAC Sequence Rule 2 and Z/E](https://iupac.qmul.ac.uk/BlueBook/P9.html#9203)

The repository's molecular comparator returned six ties on McMurry's unlabelled triene and the predicted six strict comparisons after three isotope substitutions, with each end tested from two comparison histories. On two larger skeletons we put one ¹³C at **every possible choice** of one interior site per pair, kept coordinates fixed, cleared stereo tags and reassigned stereo from 3D. RDKit 2025.09.6 returned a complete E/Z assignment and the predicted parity in all **13,440** cases. The count includes symmetry-related placements. [Molecular comparator](../../validation/ring-chronology/AlkeneCircuitParity.lean) · [Isotope replay](../../validation/ring-chronology/check_alkene_circuit_parity.py)

## A one-circuit triene can read Z,Z,Z

The one-mark condition matters. For any isotope distribution, write each path as its ¹³C pattern. If the two patterns of a pair differ, the first unequal site seen from either end selects its senior chain. The two ends can select **different** chains. For example, two opposite paths carrying one label each near opposite ends give opposite winners. Equal patterns leave a constitutional and isotopic exchange symmetry at that pair.

When every pair has unequal patterns, the general readout is exact. Add the number of E assignments to the number of paired paths whose senior chain changes from one end to the other. An odd total means one circuit. While following the chain numbered senior, the index switches at each E bond and switches again wherever a pair changes its senior chain. The parity of all switches gives the return side after a lap. Lean derives the corrected parity by following the senior chain indices from one alkene to the next and identifying the final index with the starting one. The molecular identification of those indices uses the isotope comparison above. For one label per pair the correction vanishes. [Formal isotope correction](../../validation/ring-chronology/AlkeneCircuitParity.lean)

On both C₃₆H₆₀ coordinate models, mark carbons 11, 20, 30 and 31 (one-based SDF order). Exactly one pair changes its senior chain. The **one-circuit** coordinates give **Z,Z,Z**. The **two-circuit** coordinates give **E,Z,Z** in the same bond order. The change in senior chain accounts for both results. The labels make an independent text-only readout possible. We generated isomeric SMILES for 128 seeded random patterns with unequal path words on each of four models, removed the coordinates by parsing the strings, and recovered the correct circuit count in all 512 cases. [Readout and four-label counterexample](../../validation/ring-chronology/check_alkene_circuit_parity.py)

## Coordinate evidence

The numbers in the first column are the lengths in bonds of the paired paths. Each row is an unlabelled hydrocarbon with two separately optimized coordinate models.

| Path lengths | Formula | Same-side circuits | Direct Standard InChIKeys in the order shown | Isotope placements, both models |
|---|---|---|---|---:|
| 5, 6, 7 | C₃₆H₆₀ | [Two](data/alkene-circuits/5-6-7-two.sdf) / [one](data/alkene-circuits/5-6-7-one.sdf) | `XFSPMFOWYUHZOI-SMYNYYJQSA-N` / `XFSPMFOWYUHZOI-SEUARUHQSA-N` | 1,920 |
| 4, 5, 6, 7 | C₄₄H₇₂ | [Two](data/alkene-circuits/4-5-6-7-two.sdf) / [one](data/alkene-circuits/4-5-6-7-one.sdf) | `KCIWGLSFKDHXFL-DPEOCJOMSA-N` / `KCIWGLSFKDHXFL-JMVJMCGHSA-N` | 11,520 |

We placed the double bonds tangent to a circle. Between neighboring double bonds we initialized one path on either side, exchanging their positions along one connecting ring for the one-circuit starting model. We added hydrogens and relaxed all coordinates with RDKit MMFF94. All four optimizations converged. In the stored coordinates the C=C lengths span 1.360–1.376 Å. Reoptimizing from the rounded files retained the respective circuit counts. Uniform three-bond paths, the length in the published cyclohexylidene tetraene, made a useful negative control. Our attempts to relax a one-circuit starting geometry on that short skeleton failed to retain a clear one-circuit frame. The orbit theorem permits the assignment on paper. It supplies no lower bound on its lifetime or evidence for its isolation.

**Independent electronic-structure check.** We started from each archived MMFF geometry with explicit hydrogens and optimized the neutral singlet in the gas phase without geometric restraints, using GFN2-xTB 6.7.1 at tight convergence. We then computed a numerical Hessian at each optimized geometry. All four retained their circuit count and atom connectivity. C=C lengths span 1.336–1.349 Å. Each Hessian has six external zero modes and no imaginary vibrational frequencies. This supplies evidence for local minima on this semiempirical energy surface. The electronic energy separations between these particular optimized conformers are 41.36 kcal/mol for C₃₆H₆₀ and 11.03 kcal/mol for C₄₄H₇₂, with the one-circuit conformer higher in each pair. Barriers, lowest-energy conformers within each class, and experimental lifetimes remain undetermined. [GFN2-xTB method](https://doi.org/10.1021/acs.jctc.8b01176)

| Model | Optimized Cartesian coordinates | Lowest vibrational mode (cm⁻¹) |
|---|---|---:|
| C₃₆H₆₀, two circuits | [XYZ with electronic energy](data/alkene-circuits/5-6-7-two.xyz) | [30.36](data/alkene-circuits/5-6-7-two.vibspectrum) |
| C₃₆H₆₀, one circuit | [XYZ with electronic energy](data/alkene-circuits/5-6-7-one.xyz) | [31.12](data/alkene-circuits/5-6-7-one.vibspectrum) |
| C₄₄H₇₂, two circuits | [XYZ with electronic energy](data/alkene-circuits/4-5-6-7-two.xyz) | [19.55](data/alkene-circuits/4-5-6-7-two.vibspectrum) |
| C₄₄H₇₂, one circuit | [XYZ with electronic energy](data/alkene-circuits/4-5-6-7-one.xyz) | [22.26](data/alkene-circuits/4-5-6-7-one.vibspectrum) |

The [optimization and Hessian excerpts](data/alkene-circuits/xtb-run-excerpts.txt) record convergence and the imaginary-frequency count for each job. The [file hashes](data/alkene-circuits/SHA256SUMS) identify the deposited coordinates, spectra and excerpts.

The xTB commands were `xtb start.xyz --gfn 2 --opt tight --chrg 0 --uhf 0 --parallel 1` followed by `xtb xtbopt.xyz --gfn 2 --hess --chrg 0 --uhf 0 --parallel 1`. To reproduce the starting geometry, export the corresponding SDF to XYZ retaining every explicit hydrogen and its atom order. The validation checks heavy-atom and hydrogen adjacency perceived independently from the optimized XYZ and verifies the stored vibrational mode counts.

For both larger skeletons RDKit produced the same canonical isomeric SMILES for the two configurations and assigned no individual alkene CIP code to either unlabelled structure. The two 3D SDF inputs produced different Standard InChIKeys. The coordinate reader traces the matched paths directly and retains the circuit count on twelve random atom renumberings per model. It uses only connectivity and the four projected carrier directions at each double bond. [Coordinate reader](../../tools/alkene_circuit_stereo.py)

Run the following from the repository root in a Python environment with RDKit 2025.09.6.

```sh
python tools/alkene_circuit_stereo.py docs/papers/data/alkene-circuits/*.sdf
python tools/alkene_circuit_stereo.py --isotope-smiles 'C1CC[13CH2]/C2=C3/CCCC/C(=C4\CCCCC/C(=C(\CC1)[13CH2]CCCCC2)CCCC[13CH2]4)CCC[13CH2]3'
python validation/ring-chronology/check_alkene_circuit_parity.py
```
