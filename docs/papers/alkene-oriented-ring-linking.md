# A double bond can distinguish the handedness of two interlocked carbon rings

[Download the coordinate files and replays](data/alkene-link-types/reproduction.zip). Run the molecular checks from the extracted directory.

Two unsubstituted carbon rings are joined by a single C=C bond between one carbon of each ring. At either end of the alkene the two ring arms tie in constitutional priority. Yet if the rings thread through each other, the alkene can distinguish the molecule from its mirror. The two structures cannot be superposed by a continuous motion that keeps the rings disjoint and preserves the same-side matching at the double bond.

We found this distinction in four computed hydrocarbon pairs. At each ring size the linked structure, its reflected coordinates and a structure with spatially separated cycles give the same canonical isomeric SMILES and full Standard InChI in RDKit 2025.09.6. A signed measurement on the carbon coordinates distinguishes all three. [Coordinate reader](../../tools/alkene_ring_linking.py) · [Structures, quantum inputs and results](data/alkene-linked-rings/)

![Carbon skeletons of the computed C32H60 linked alkene, its mirror, and the separated-ring control. The two interlocked structures give opposite signs.](data/alkene-linked-rings/ring-linking.svg)

## What gives the sign a molecular meaning?

Start at each end of the double bond and choose one of the two outgoing ring bonds. Walk each ring in the chosen direction. Compute the ordinary signed linking number, *L*, of those two oriented polygons. Use *J = L* if the two chosen bonds lie on the same side of the alkene, and *J = −L* if they lie on opposite sides. Thus the alkene supplies a **relative orientation** even though it gives no individual ring a preferred direction.

Reversing one walk changes the sign of *L* and exchanges same with opposite. The two changes cancel in *J*. Reversing both walks or interchanging the rings also preserves *J*. Reflection preserves the same-side pairing and changes the sign of *L*. Consequently, every nonzero *J* distinguishes a structure from its mirror under the stated constraints. The choice to use the same-side pair for the positive convention is ours. We propose no IUPAC letter for the result. Signed linking and its behavior under orientation changes are classical. [Ozsváth, Stipsicz and Szabó, §2.1](https://web.math.princeton.edu/~petero/GridHomologyBook.pdf#page=24)

There are two separate obstructions. A continuous deformation of disjoint rings preserves *L* for a fixed choice of walks. A deformation that preserves the alkene matching preserves the second sign. If the matching becomes undefined, the handedness result no longer follows even if the rings remain interlocked. Likewise, *J = 0* alone does not establish that two rings are unlinked or that a molecule is achiral. For each zero control we found a plane strictly separating the two carbon polygons. The C=C joining their vertices still crosses that plane.

## Eight optimized substrates and their mirrors

| Carbons per ring | Formula | *J* of deposited linked geometry | Lowest internal mode, linked / separated (cm⁻¹) | Linked minus separated electronic energy (kcal/mol) |
|---:|---|---:|---:|---:|
| 12 | C₂₄H₄₄ | +1 | 63.01 / 24.21 | 229.5 |
| 16 | C₃₂H₆₀ | −1 | 37.03 / 12.44 | 92.6 |
| 20 | C₄₀H₇₆ | −1 | 19.11 / 7.97 | 39.7 |
| 24 | C₄₈H₉₂ | −1 | 6.75 / 4.50 | 8.3 |

For each size we optimized a linked and a separated starting structure as neutral singlets with GFN2-xTB 6.7.1, without restraints, then computed the Hessian. All eight structures have positive internal frequencies. Distance-based connectivity from the optimized XYZ reproduces every bond in the supplied SDF, including the hydrogens. The central C=C Wiberg indices in the linked structures range from 1.77 to 1.84. The local geometry is much more distorted in the smallest model. Of its four projected carrier-pair angles, the furthest lies 77.2° from the nearer parallel or antiparallel direction (90° would make that comparison singular). The corresponding maximum is 9.2° in the 24-carbon-ring model. Reflections are exact coordinate operations on the optimized structures. The energy differences compare **one selected minimum in each class**. In particular the 8.3 kcal/mol value is neither a free energy nor a racemization barrier. No global conformer search, synthesis, optical resolution or interconversion measurement was performed. [GFN2-xTB method](https://doi.org/10.1021/acs.jctc.8b01176) · [Quantum replay instructions](data/alkene-linked-rings/README.md)

## What a carbon-13 tracer would remember after cleavage

Choose a carbon-13 site on each ring away from the alkene carbon and its diametrically opposite site. The shorter path to the label now gives each ring a direction. With both labelled arms senior, ordinary *Z* means to retain their signed linking number and *E* means to negate it. Both choices reproduce the original unlabelled *J*. A label at the diametrically opposite carbon leaves the two arms tied. We tested every placement of one label on a non-alkene carbon of each ring, **2,472 placements** over the eight structures, including all the tied controls. These are calculated isotopologues.

This gives a testable distinction between retaining a mechanical link and retaining its **sign**. If the central alkene alone is cleaved to give two cyclic ketones without opening either ring or allowing strand passage, the originally linked pair stays mechanically interlocked. The carbonyl carbon anchors the identity of the old alkene terminus. A single adjacent carbon-13 on each ring selects a direction that survives loss of the C=C. Choosing the two labels on the same side before cleavage makes the oriented product linking number equal to the original *J*. With either unlabelled ketone left independently reversible, sequence information alone does not select both directions.

For the 12- and 16-carbon rings we actually built the two-ketone product graphs and optimized them. Both retained absolute linking number one, both carbonyl bonds and all other expected bonds. The lowest internal frequencies are 70.81 and 39.56 cm⁻¹, respectively. The deposited atom correspondence verifies the signed isotope prediction as well. An initial unconstrained force-field preparation of the smaller product lost the link. Gradually relaxing positional restraints during preparation preserved it, after which the quantum optimization and Hessian used **no restraints**. These endpoints do not establish a reaction path, yield, or the lifetime of either parent enantiomer. [Molecular and isotope replay](../../validation/ring-chronology/check_alkene_ring_linking.py)

## Relation to experimental chemistry

**James A. Marshall and Morris Lewellyn** synthesized the bridge-trans and bridge-cis [10.10]betweenanene structures in 1977. Their footnote 8 explains why equal bridges defeat the usual E/Z distinction. Their two bridges run between the alkene carbons. Here each alkene carbon belongs to a separate ring, so those two rings can carry a linking number. The betweenanene experiment motivates the equal-arm question and does not establish these proposed hydrocarbons. [Original paper, including footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2)

**Pairault, Rizzi, Lozano, Jamieson, Tizzard and Goldup** experimentally demonstrated an especially close precedent. An exocyclic double bond orients one ring of a catenane and the resulting chirality depends on Euclidean geometry. In our models a *shared* exocyclic C=C establishes the relative orientation of two constitutionally reversible rings. Covalently bridged interlocked rings are established *pretzelanes*, and cleavage of a covalent bridge to release a catenane has experimental precedents. Our contribution is the orientation-independent test for this shared-alkene construction, the isotope prediction, and reproducible computed examples. We make no claim of first discovery of mechanical chirality or of a new experimental compound. [Pairault et al., *Nature Chemistry* (2023)](https://doi.org/10.1038/s41557-023-01194-1) · [Pretzelanes and bridge cleavage, including Schill’s precedent](https://doi.org/10.1039/D5OB00031A)

## How the result was checked

The reader verifies that the carbon segments embed without intersections. It uses integer coordinates on a specified grid, rejects an ambiguous four-carrier matching, and counts signed crossings in a projection. A second calculation sums solid angles directly in 3D. Reflections, random atom permutations, and changes of projection were tested. Lean proves the orientation and reflection laws for the signed measurement and evaluates the integer crossing sums and local carrier geometry on the eight deposited substrate SDFs. The topological invariance of the classical linking number is supplied by the cited mathematics. [Lean source](../../validation/ring-chronology/AlkeneOrientedLink.lean) · [Python replay](../../validation/ring-chronology/check_alkene_ring_linking.py)

The previously deposited C₄₆ cage did not yield this effect in our screen of its disjoint ring pairs. The present examples are a different molecular family. They identify information a complete ring-structure record would have to retain beyond local CIP assignments and an unembedded connection table.

[Follow-up: ring embeddings at fixed E/Z, including a chiral example with zero linking number](alkene-whitehead-stereochemistry.md)
