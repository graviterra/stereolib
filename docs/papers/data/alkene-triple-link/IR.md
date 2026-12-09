# A single carbon isotope exchanges the narrow and wide alkene doublets in two calculated geometries

The two E,E bridges in three [C₇₀H₁₃₂O₂ diether minima](../../borromean-alkene-configurations.md) each carry a distinct C=C stretching mode. Their calculated separation is 1.79 cm⁻¹ in the structure with triple-ring invariant −1, 27.14 cm⁻¹ at +1 and 7.79 cm⁻¹ in the unlinked control. Increasing the mass of **atom 43 alone** to ¹³C exchanges the narrow and wide separations of the two linked structures. The new separations are **27.12 and 1.66 cm⁻¹**, respectively. All calculations below use the original three GFN2-xTB force fields at fixed geometry.

## Where the stretching occurs

The numbers 19, 33, 43 and 57 are one-based atom indices in the deposited files. Atoms 33 and 43 belong to the middle ring. For each of 606 internal modes we projected the mass-weighted normal vector onto the normalized bond-length gradient for C19=C33 and, separately, C43=C57. These gradients are orthogonal because the bonds share no atom. The two largest combined squared overlaps in every geometry belong to modes 479 and 480 in the original frequency table. They contain 92–97% combined stretch character. Every other mode has at most 1.1% using the printed vectors. Even after allowing for their two-decimal displacement precision, the two assigned modes exceed 88% and all others remain below 1.8%.

| Ring invariant | Mode | Wavenumber (cm⁻¹) | IR intensity (km mol⁻¹) | C19=C33 squared overlap | C43=C57 squared overlap |
|---|---:|---:|---:|---:|---:|
| −1 | 479 | 1660.80 | 38.00 | 0.903 | 0.014 |
| −1 | 480 | 1662.59 | 33.32 | 0.015 | 0.908 |
| +1 | 479 | 1638.29 | 30.90 | 0.918 | <0.001 |
| +1 | 480 | 1665.43 | 39.51 | <0.001 | 0.929 |
| 0 | 479 | 1697.80 | 73.26 | <0.001 | 0.964 |
| 0 | 480 | 1705.59 | 27.84 | 0.967 | <0.001 |

The frequency difference between the two linked geometries is concentrated on one bridge. C19=C33 falls by 22.51 cm⁻¹ from the −1 to the +1 geometry, while C43=C57 rises by 2.85 cm⁻¹. Even at the 1.79 cm⁻¹ separation the lower and upper modes each retain more than 98% of their *two-bond* stretch character on a single bridge. In the unlinked control the lower mode belongs to the other bridge.

## Why the isotope exchanges the separations

Putting ¹³C at atom 43 lowers the C43=C57 stretching frequency by about 29 cm⁻¹ in both linked geometries. This moves the two initially close modes apart in the −1 structure and brings the initially separated modes close together in the +1 structure. The stretching assignments were recomputed across all modes after each edit, without assuming that either the mode number or frequency order would be preserved.

| Ring invariant | No label | ¹³C at atom 33 | ¹³C at atom 43 |
|---|---:|---:|---:|
| −1 | 1.79 | 31.20 | 27.12 |
| +1 | 27.14 | 56.00 | 1.66 |
| 0 | 7.79 | 24.20 | 38.32 |

All entries are absolute separations in cm⁻¹. Exchanging the ends of the E,E molecular graph also exchanges atoms 33 and 43. A drawing of the constitution alone does not select the deposited atom 43. If either middle-ring site is labelled, the unordered pair of predicted separations is {27.12, 31.20} at −1, {1.66, 56.00} at +1 and {24.20, 38.32} for the unlink. A mixed sample would superpose the bands, with weights determined by the populations and transition intensities. Averaging the two separations would not give its spectrum.

## Reproduce the calculation

From the repository root run the [NumPy replay](../../../../validation/ring-chronology/check_diether_ir.py).

```sh
OPENBLAS_NUM_THREADS=1 python3 validation/ring-chronology/check_diether_ir.py
```

The three `diether-*-24.g98.out.gz` files preserve the complete original xTB mode outputs. The header identifies xTB as their producer. For each output the replay checks its orientation against the optimized XYZ, obtains the two bonds from the accompanying SDF and checks the projections using Cartesian axes in the frame of the eigenvectors. For a unit mass-weighted eigenvector with atomic components qᵢ and a unit direction e along bond i–j, the signed overlap is

```text
e · (qⱼ / √mⱼ − qᵢ / √mᵢ) / √(1/mⱼ + 1/mᵢ).
```

The signs of eigenvectors are arbitrary. All assignments use squared overlaps. The [xTB 6.7.1 Hessian routine](https://github.com/grimme-lab/xtb/blob/v6.7.1/src/hessian.F90#L347-L383) projects out overall motions and then mass-weights the force constants. We diagonalize M⁻¹ᐟ² H M⁻¹ᐟ² using the existing compressed Cartesian Hessians. Unchanged masses are the [xTB defaults](https://github.com/grimme-lab/xtb/blob/v6.7.1/src/param/atomicmass.f90#L33-L40) in u, H 1.00794075, C 12.01073590 and O 15.99940492. Each edit replaces one carbon mass with [13.00335483507 u](https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ele=C). The unchanged-mass replay recovers all 606 original frequencies within 0.001 cm⁻¹ and both assigned frequencies within 0.00011 cm⁻¹. See also the [independent two- and four-carbon isotope replay](../../../../validation/ring-chronology/check_diether_isotope_ir.py).

These are unscaled harmonic predictions for one isolated minimum per ring state. Absolute frequencies, linewidths, populations and experimental resolution are separate issues. Isotope-edited transition intensities were not calculated. The two opposite signs describe distinct embeddings and do not denote an enantiomer pair. These calculations identify a label, a pair of vibrations and a control for testing the proposed comparison. They do not establish a universal spectroscopic identifier of the ring invariant.
