# Optical calculations for freely relaxed linked-ring conformers

The [research note](../../alkene-link-ecd-minima.md) gives the findings. These directories use the software, spectrum columns, units, 10 eV cutoff and replay commands in the [original optical package](../alkene-link-ecd/README.md). For each additional spectrum we retain its input and both quantum logs. New nuclear geometries also include the start, GFN2-xTB optimization log and Wiberg file. Use xTB 6.7.1 with `--gfn 2 --opt verytight --parallel 1` for these unrestrained optimizations. Separate numerical Hessians used the same GFN2 Hamiltonian and are retained as `hess.log.gz` and `vibspectrum` when available. The local xTB binary path was shortened in the logs.

## Sampling and controls

* Eight independently calculated spectra use exact inputs from the [alkene link-type archive](../alkene-link-types/). The original Hopf and Whitehead C₆₄ structures have negative internal modes. The positive-Hessian Whitehead successors both gave positive corrected velocity strengths near +86 for their first bright transition.
* In the C₆₄ Hopf series, seeds 301–324 start from the positive-Hessian `hopf-min-32.sdf`. For each carbon in atom order, NumPy's `default_rng(seed)` assigns an independent normal displacement, with standard deviation 0.65 Å on odd seeds and 1.00 Å on even seeds. Hydrogens move with their parent carbons. RDKit MMFF94 refines with a 100 Å nonbonded threshold and a limit of 5,000 iterations. There were 20 starts with *J* = −1 and four with *J* = +1. The four (303, 309, 311 and 322) were reflected in x before electronic optimization so their spectra refer to the same *J* convention. These starting perturbations are a way of searching geometries, not physical trajectories.
* A second, targeted group, seeds 401–412, repeats that procedure using the full-precision, freely optimized coordinates of the first positive-signal candidate, seed 312. These samples are correlated. No thermal weights, yields or global energy ranking follow.
* For a separate check we rotated the two O–H groups of the [syn and anti Hopf diols](../alkene-link-types/) in all nine combinations of −120°, 0°, +120°, then optimized freely. In `syn-ij` and `anti-ij`, digits 0, 1, 2 mean −120°, 0°, +120° relative to the respective deposited partner–junction–O–H dihedrals. Only syn-01 met the original brightness threshold anywhere below 10 eV. This auxiliary trial supplies no pair of opposite first-bright diol signals.
* `-mirror` reflects every x coordinate. `-center` subtracts the mass-weighted center, using 12.011 for carbon and 1.008 for hydrogen, and reruns the entire optical calculation. The centered C₄₈ `linked-24`, `conf-234` and `constrained_-40` cases use the corresponding [earlier inputs](../alkene-link-ecd/). Historical evidence was left intact.
* We computed Hessians selectively, after seeing the optical results. Every retained Hessian is reported, including the negative internal frequency in seed 301. The lowest internal frequency is read from all 3*N*−6 internal modes, independently of the program's printed counter for significant imaginary modes. For example, seed 301's −2.94 cm⁻¹ does not increment the program's counter. It excludes this structure from the strict minima.

The fixed-energy interval was identified after examining the spectra. The verifier subsequently checks its whole two-dimensional energy/width domain with rational arithmetic. The resulting mathematical guarantee is conditional on the deposited, finite stick model. Solvent effects, vibronic line shapes, temperature populations, alternative electronic Hamiltonians and experimental uncertainty remain outside this calculation.

## Verification

```sh
python3 validation/ring-chronology/check_alkene_link_ecd_minima.py
```

The focused replay needs RDKit and reads the [checksummed files](SHA256SUMS). It does not call Lean, xTB or sTDA. The [earlier verifier](../../../../validation/ring-chronology/check_alkene_link_ecd.py) supplies independent C₄₈ controls. The coordinate comparison includes optional rigid rotations represented by integer quaternions. Their denominators and centroids are retained exactly. Every deformation assertion concerns carbon bonds only, with all four predicted local alkene pairing signs required throughout.
