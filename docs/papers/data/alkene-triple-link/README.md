# Three rings joined by two alkene bridges

[Research note](../../borromean-alkene-configurations.md) · [Interactive interpolation of the two hydrocarbon minima](interpolation.html) · [Fully saturated products](../diether-hydrogenation/README.md) · [Rotate the thirty configurations](thirty-configurations.html)

The filenames ending in `.start.xyz` give the explicit-hydrogen inputs actually submitted to GFN2-xTB. Each optimized result has a full-decimal XYZ file, a rounded V2000 SDF with its intended connection table, the printed Wiberg bond orders and a compressed calculation log. Structures that had a separate vibrational calculation also include its frequency table and log. The SDF is for exchanging geometry and connectivity. Its conventional stereo fields do not encode the three-ring distinction. All coordinates are in ångströms.

| File stem | Molecular system | Evidence |
|---|---|---|
| `negative-24`, `positive-24` | Two C₇₂H₁₃₆ structures with ring signs −1 and +1 | Positive internal frequencies, same embedded carbon graph on the explicit connecting path |
| `unlink-24`, `unlink-refined-24`, `unlink-refined-alt-24` | C₇₂H₁₃₆ unlinked controls | Initial structure has one mode at −6.67 cm⁻¹. Reoptimization from opposite displacements gives positive internal frequencies |
| `diether-negative-24`, `diether-positive-24`, `diether-unlink-24` | Three E,E structures of C₇₀H₁₃₂O₂ | Positive internal frequencies and the same Standard InChI. The element-labelled embedding gives −1, +1 or 0 without using bond orders |
| `negative-20`, `unlink-20` | C₆₀H₁₁₂ smaller linked and unlinked structures | Positive internal frequencies |
| `ketones-20`, `ketones-24` | Three separate cyclic carbonyl products per model | Positive internal frequencies, retained Borromean link and two explicit carbon-skeleton cleavage interpolations |
| `separate-molecules-16` | Three separate C₁₆H₃₂ molecules | Positive internal frequencies and verified Borromean link |
| `linked-N`, `control-N` for N = 32, 40, 48 and the `-seed` files at N = 40 | Three larger carbon rings joined by C=C bonds | Unrestrained optimized geometries. No Hessians. The seed-5 linked geometry has sign +1, while the other linked C₁₂₀ entries have −1 |

## Reproduce the electronic calculations

Use xTB 6.7.1, the neutral closed-shell GFN2 model and an isolated molecule or assembly. Starting geometries were prepared with explicit hydrogens in RDKit and MMFF94. All results reported at GFN2 were computed without restraints. In an empty working directory containing the appropriate input, run the following. The two displaced C₇₂ unlinks use `--opt verytight` in place of `--opt tight`. Run the Hessian command only to reproduce a deposited frequency calculation.

```sh
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
xtb input.start.xyz --gfn 2 --opt tight --parallel 1 > opt.log 2>&1
xtb xtbopt.xyz --gfn 2 --hess --parallel 1 > hess.log 2>&1
```

The reported energies are gas-phase electronic energies, uncorrected for zero-point energy or entropy. Each ring topology is reestablished from its output coordinates. A starting topology alone cannot certify an optimized result. The smaller 16-carbon-per-ring bridged trial changed connectivity and is excluded. Two short intercomponent C···O contacts in the cleaved models are disclosed and numerically pinned. They are extra Wiberg entries. Neither changes the connection table independently recovered from XYZ.

## Replay the deposited coordinates

In the extracted repository layout, use Python with NumPy and RDKit (tested with RDKit 2025.09.6).

```sh
python validation/ring-chronology/check_alkene_triple_link.py
python validation/ring-chronology/check_alkene_triple_size.py
python validation/ring-chronology/check_brunnian_braid.py
python validation/ring-chronology/check_diether_ir.py
OPENBLAS_NUM_THREADS=1 python validation/ring-chronology/check_diether_isotope_ir.py
```

The first replay checks the complete vibrational spectra, energies, Wiberg entries, XYZ bond perception, topological readings, ordinary stereodescriptors, reflection, atom renumbering, the exact continuous paths and correspondence to the three raw diagrams in the Lean file. The size replay certifies the topology and bond graph of every larger conformer individually. Reidemeister reductions can establish a link type when they succeed. The finite recognizer makes no inference from a search failure. The three molecular diagrams and their reflection law are also verified in the standalone Lean 4.28.0 file [AlkeneTripleLink.lean](../../../../validation/ring-chronology/AlkeneTripleLink.lean). Follow the repository’s [bounded build guidance](../../../../BUILDING.md) if compiling locally. The formal reflection result applies to the signed diagram expression. The molecular graph and coordinate checks are executable Python certificates.

Each sublink test deletes a ring and ignores the inter-ring bridges. The interpolation tests retain all declared carbon bonds for the hydrocarbon alkene switch, or all carbon ring bonds for cleavage. They do not calculate a reaction coordinate, excitation, energy barrier or mechanism. The inequalities apply to the supplied coordinates and specified paths.

[Harmonic IR comparison of the E,E diethers](IR.md) · [Four-ring data](../alkene-quadruple-link/README.md) · [Independent electronic circular dichroism tests](../alkene-link-ecd-minima/README.md)
