# Two freely relaxed linked-ring conformers have opposite circular dichroism

**Can the lowest bright transition change its optical sign while the ring configuration stays fixed, without applying a torsional restraint?** Two computed local minima of the same C₆₄H₁₂₄ hydrocarbon answer yes within GFN2-xTB and sTDA-xTB. Both contain two 32-carbon rings in a Hopf link with alkene-oriented linking number *J* = −1. One first transition favors the opposite circular polarization to the other. Both minima have strictly positive internal vibrational frequencies. An exact path of their carbon skeletons connects them without a strand passage or a change of alkene matching.

## The lowest bright transition in C₆₄H₁₂₄

| Unrestrained search result | Lowest internal frequency (cm⁻¹) | First transition (eV, nm) | Oscillator strength *f*ₗ | Corrected velocity *R*ᵥ | Length *R*ₗ | *R*ₗ after centering |
|---|---:|---:|---:|---:|---:|---:|
| Seed 318 | 9.52 | 6.6151, 187.4 | 0.301 | −24.59 | −42.96 | −42.98 |
| Seed 410 | 9.22 | 5.9793, 207.4 | 0.104 | +7.32 | +15.69 | +8.20 |
| Seed 303, corroborating geometry | 7.45 | 6.1686, 201.0 | 0.137 | +4.37 | +6.81 | +16.53 |

Rotatory strengths are in 10⁻⁴⁰ cgs. All three transitions are the first electronic root and exceed the previously used brightness threshold of *f*ₗ ≥ 0.05. The leading orbital contributions differ between the conformers. This comparison concerns the sign of the lowest bright transition in each structure. No adiabatic assignment of individual excited states is assumed.

Each sign was checked on independently reflected and center-of-mass-translated coordinates. Reflection reverses the signal. Translation changes the corrected velocity strength by less than 0.001 in each case, while the approximate length-form strengths depend appreciably on the coordinate origin. The endpoint signs in the table survive both choices of origin. Several other screened geometries gave different signs in the two gauges, which is a reason to keep these checks.

Unrestrained electronic energies put seed 410 **10.08 kcal mol⁻¹ above** seed 318 and seed 303 10.66 kcal mol⁻¹ above it. These comparisons demonstrate a conformational possibility without implying comparable populations. We verified every covalent bond independently from distances and Wiberg bond indices. Each geometry gives the elementary Hopf diagram in a regular projection with its inter-ring C=C unobscured. A three-segment path connects samples 318 and 410 through the deposited Hopf minimum and sample 312 with every carbon retaining its identity. One segment uses a proper rotation and an alignment of carbon centroids. For each segment **2,080 pairs of heavy bonds** remain embedded and four signed projected arm comparisons retain their strict signs throughout. The corroborating 303 geometry also connects directly to 318 after reversing the order of the equivalent atoms around one unlabelled ring and applying a proper rotation and translation. This is a geometric certificate. It supplies no activation barrier.

## One fixed photon-energy interval in C₄₈H₉₂

The two [previously verified C₄₈H₉₂ minima](alkene-link-ecd.md) make a complementary prediction at the **same excitation energy**. Their first transitions both have negative rotatory strength. Their fourth transitions lie close in energy and have opposite signs.

| C₄₈H₉₂ conformer | Fourth root (eV) | *f*ₗ | *R*ₗ | Corrected *R*ᵥ |
|---|---:|---:|---:|---:|
| Original minimum | 7.3138 | 0.270 | −43.05 | −23.64 |
| Seed 234 minimum | 7.3609 | 0.200 | +12.06 | +10.19 |

![The two C48 conformers have opposite predicted ECD near 7.36 eV. The shaded interval retains its sign in both gauges over a range of line widths.](data/alkene-link-ecd-minima/c48-band.svg)

Overlapping transitions could have erased this difference. We summed every calculated stick with a peak-normalized Gaussian of common full width at half maximum *w*. For the archived stick spectra the resulting ECD signs are opposite at **every energy from 7.32 through 7.40 eV** (169.4–167.5 nm) and **every width from 0.15 through 0.40 eV**. This holds in both gauges and after recentering each structure. The figure uses the corrected velocity form and *w* = 0.25 eV.

The interval check uses exact rational bounds on each Gaussian factor, 2 raised to the power −4((*E*−*Eᵢ*)/*w*)². For each stick the nearest and farthest possible energy offsets and the two limiting widths bound this exponent. Rounding its bounds outward to integers gives dyadic bounds on the factor. Summing with the sign of each stick taken into account gives an absolute response greater than 3.16 in the peak-normalized units throughout the stated intervals. The oscillator-strength envelope exceeds 0.067 throughout. The common positive frequency factor in an ECD line shape does not affect this sign. The bounds certify the rounded, truncated 10 eV stick model and the specified line-shape family. They do not provide a theoretical error bar on the molecule's actual spectrum. A separate exact interpolation checks 1,176 heavy-bond pairs and preserves *J* = −1 between these two minima.

## How far the result reaches

A circular dichroism sign at one band can depend on conformation even when the link, the alkene arm pairing and the molecular constitution remain unchanged. This provides a counterexample to an unconditional sign assignment in the model. Comparing full spectra against conformer populations and independent electronic-structure calculations remains necessary for an experimental assignment. Neither candidate hydrocarbon has been synthesized or measured in this work.

[Grimme and Bannwarth (2016)](https://doi.org/10.1063/1.4959605) developed sTDA-xTB and included E-cyclooctene as an ECD example. [Marshall and Lewellyn (1977)](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) synthesized equal-bridge betweenanenes whose two rings share the double bond as an edge. The two disjoint rings in the present models are joined by an exocyclic C=C. Neither an optical sign nor *J* assigns a new CIP descriptor here.

[Search protocol, coordinates, spectra and logs](data/alkene-link-ecd-minima/README.md) · [Independent numerical and exact geometric replay](../../validation/ring-chronology/check_alkene_link_ecd_minima.py)
