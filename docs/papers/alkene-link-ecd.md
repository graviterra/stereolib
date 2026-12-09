# A linked alkene can reverse a circular dichroism signal while retaining its handedness

[Download the coordinate files and replays](data/alkene-link-types/reproduction.zip). Run the molecular checks from the extracted directory.

Could a single optical transition reveal which way two carbon rings are interlocked? In four computed hydrocarbons, the first bright transition has the same sign as the alkene-oriented linking number *J*. A controlled twist of the largest molecule breaks that correspondence. Its first transition stays bright and reverses its predicted electronic circular dichroism (ECD), while an exact geometric check shows that *J* stays at −1 along the entire coordinate interpolation.

Here *J* is the signed linking number of the carbon rings, oriented relative to each other by their common exocyclic double bond. It changes sign upon reflection. Its sign convention and molecular construction are given in the [original linked-ring study](alkene-oriented-ring-linking.md). Rotatory strength measures a transition's preference for one circular polarization over the other. We report the program's length form (*R*ₗ) and corrected velocity form (*R*ᵥ), in units of 10⁻⁴⁰ cgs. The calculation uses gas-phase, vertical [sTDA-xTB](https://doi.org/10.1063/1.4959605) on the deposited geometries. “Bright” here means length-form oscillator strength of at least 0.05.

## What the mirror controls establish

| Carbons in each linked ring | *J* | First bright transition (eV) | *R*ₗ | *R*ᵥ |
|---:|---:|---:|---:|---:|
| 12 | +1 | 1.6922 | +142.85 | +83.27 |
| 16 | −1 | 3.6147 | −195.25 | −132.42 |
| 20 | −1 | 5.0784 | −169.85 | −113.58 |
| 24 | −1 | 6.1856 | −59.46 | −40.30 |

We calculated a fresh wavefunction and spectrum for the reflected coordinates of each linked structure and its separated-ring counterpart. **All 469 paired transitions** agreed in energy and both oscillator strengths to the precision reported by the program. Both rotatory strengths reversed sign for every pair. An exactly planar ethylene control gave absolute rotatory strengths below 0.0002 across all eight roots. The four separated-ring controls had nonzero ECD at their chosen conformations despite having *J* = 0. Those controls distinguish mirror sensitivity from specificity for interlocking.

## An optical sign reversal in the same linked molecule

For C₄₈H₉₂ we displaced a carbon dihedral about the central double bond using a harmonic restraint and allowed all coordinates to relax. The two endpoints agree in covalent connectivity by independent distance and GFN2-xTB Wiberg checks. The first transition at both endpoints is dominated by HOMO → LUMO (reported amplitudes 0.92 and 0.96).

| Geometry | Realized dihedral | *J* | First excitation (eV) | Oscillator strength *f*ₗ | *R*ₗ | *R*ᵥ |
|---|---:|---:|---:|---:|---:|---:|
| Deposited minimum | −170.97° | −1 | 6.1856 | 0.293 | −59.46 | −40.30 |
| Restrained, nominal −20° shift | +170.58° | −1 | 6.2132 | 0.268 | −18.14 | −13.92 |
| Restrained, nominal −30° shift | +161.32° | −1 | 6.1581 | 0.335 | +2.54 | +0.70 |
| Restrained, nominal −40° shift | +151.98° | −1 | 6.0126 | 0.406 | +46.76 | +29.48 |

The strongest positive endpoint lies 10.29 kcal mol⁻¹ above the deposited minimum in an **unrestrained single-point** GFN2-xTB energy calculation. Its central C=C Wiberg index is 1.831. This structure was produced by a restraint. We have no evidence that it is a populated, freely relaxed conformer.

![Length and corrected velocity forms of the first transition reverse sign at fixed J. Points are separate spectral calculations.](data/alkene-link-ecd/path-spectrum.svg)

The straight interpolation of Cartesian coordinates from the original minimum to the −40° endpoint admits an exact check on the deposited decimal heavy-atom coordinates. Strict separating planes keep each of the 1,176 heavy-bond pairs embedded throughout. For each of the four alkene carrier comparisons, the projected dot product has a numerator separately linear in four vector arguments. Every one of its 16 endpoint evaluations has the required strict sign, so their convex combination has that sign throughout. Together these checks certify that the path cannot change *J*. This straight interpolation is a geometric construction. No minimum-energy path is asserted.

At nine intermediate points we recomputed the spectrum. At fractional displacement 0.741 the first transition is still bright (*f*ₗ = 0.335) while *R*ᵥ = −0.0814. By 0.750 it reaches +0.831. The length form changes sign earlier, between 0.720 and 0.730. Both forms agree on the endpoint reversal, while the location of a near-zero response depends on the approximation. The exact certificate concerns only the geometry.

## What survives free relaxation

Of 28 seeded perturbations of the original C₄₈ geometry, 22 converged in a force field with *J* = −1 and were taken through unconstrained GFN2-xTB optimization. All 22 retained the drawn connectivity and *J*. Their first bright *R*ᵥ values range from −85.99 to −11.65. Four additional torsion-seeded, freely relaxed endpoints also gave negative signs. These are correlated searches from one original structure.

The lowest-energy sampled conformer, seed 234, is a second verified local minimum. It lies **3.50 kcal mol⁻¹ below** the previously deposited linked minimum, has no imaginary frequencies, and has a lowest internal frequency of 17.78 cm⁻¹. Its first bright *R*ᵥ is −14.82. The electronic energy difference from the earlier separated-ring minimum drops from 8.26 to 4.76 kcal mol⁻¹ for these selected structures. The separated-ring conformers were not resampled. Neither quantity is a global minimum difference or an interconversion barrier.

## Relation to prior chemistry and experimental interpretation

[James A. Marshall and Morris Lewellyn (1977), particularly footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2), synthesized the cis and trans equal-bridge [10.10]betweenanenes and explained the difficulty with an E/Z distinction there. Their two rings share the alkene as an edge. The two rings here are disjoint carbon cycles joined by an exocyclic alkene. Their work motivates the equal-arm comparison and supplies no ECD assignments for these models. [Pairault and colleagues (2023)](https://doi.org/10.1038/s41557-023-01194-1) provide the closer experimental precedent for an exocyclic alkene orienting a ring of a catenane. [Grimme and Bannwarth (2016)](https://doi.org/10.1063/1.4959605) discuss an ECD calculation for E-cyclooctene in their supplementary Figure S5.

For these proposed hydrocarbons, the result is a falsifiable prediction about individual geometries. A measured ECD assignment would need conformer populations, a comparison with the full spectrum and an independent electronic-structure check. The unusually low excitation in the strained 12+12 linked model and the differences between oscillator-strength forms give particular reason for caution. No spectrum has been measured, no universal ECD sign rule follows, and this work introduces no CIP descriptor.

[Coordinates, full stick spectra, logs and replay instructions](data/alkene-link-ecd/README.md) · [Focused verifier](../../validation/ring-chronology/check_alkene_link_ecd.py)
