# Coordinate evidence for linked carbocycles at fixed E/Z

See the [research note](../../alkene-whitehead-stereochemistry.md) for interpretation and the [complete coordinate replay](../../../../validation/ring-chronology/check_alkene_link_types.py). The number after a structure name counts carbon atoms per ring. Each parent is one hydrocarbon. The two rings in the `free` control are spatially separated but covalently connected. The ketone coordinate file contains two molecules.

The `.sdf` files contain intended bonds and four-decimal optimized geometries. The `.xyz` files give the full-precision geometries with energies and gradients. The `.start.xyz` files are exact inputs for the unrestrained GFN2-xTB optimizations. The `.wbo` and `.vibspectrum` files come from xTB. The compressed optimization and Hessian logs retain the program settings and results with the local executable path shortened. The four-ring illustration projects the carbon coordinates along directions certified by the exact diagram reader. Isotope substitutions and reflections are applied at replay time.

The original Whitehead C₆₄ parent has one negative internal frequency (−28.54 cm⁻¹). The original Hopf C₆₄ parent has two (−6.48 and −0.94 cm⁻¹). Their topology is certified and neither original geometry qualifies as a positive-Hessian minimum. The ketone pair has one unusual intercomponent C···H contact, explicitly pinned in the replay. A smaller trial Whitehead structure with two 24-carbon rings failed the independent covalent-connectivity check and was excluded. No minimum viable ring size is inferred.

Displacements along the first negative mode followed by unrestrained reoptimization yielded the positive-Hessian successors `whitehead-min-32` (+27.97 cm⁻¹), `whitehead-second-32` (+24.04 cm⁻¹) and `hopf-min-32` (+1.76 cm⁻¹). The Whitehead successor commands retained `--opt tight`. For the Hopf successor use `--opt verytight`. An opposite Hopf displacement still had a negative mode at −4.87 cm⁻¹ and is excluded from the positive-minimum set. The 0.28 Å maximum-atom displacements used the first imaginary normal mode from xTB's Gaussian-format Hessian output aligned with the input coordinate frame. The full inputs for the three successors are archived. Every tabulated isotope test on a minimum uses the parent's electronic geometry with mass labels applied in software. Individual isotopologue Hessians were not calculated.

## Reproduce the molecular checks

From the repository root, use Python with NumPy and RDKit (study version 2025.09.6).

```sh
python3 validation/ring-chronology/check_alkene_link_types.py
python3 validation/ring-chronology/check_link_type_cip_collisions.py
python3 validation/ring-chronology/check_positive_link_type_cip_collisions.py
python3 validation/ring-chronology/check_whitehead_cleavage_embedding.py
python3 validation/ring-chronology/check_linked_diol_stereo.py
python3 validation/ring-chronology/check_alkene_braid_family.py
python3 validation/ring-chronology/check_32_carbon_braid.py
python3 validation/ring-chronology/check_ring_link_diagram.py
python3 validation/ring-chronology/alkene_link_mirror_path.py
python3 validation/ring-chronology/check_alkene_link_ecd.py
```

To repeat an original electronic-structure calculation, copy its `.start.xyz` to an empty directory as `start.xyz`. Use xTB 6.7.1 with its matching parameter directory. Numerical differences can select another minimum in a flexible ring.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_STACKSIZE=64M
xtb start.xyz --gfn 2 --opt tight --parallel 1 > opt.log 2>&1 &&
  grep -q 'GEOMETRY OPTIMIZATION CONVERGED' opt.log &&
  xtb xtbopt.xyz --gfn 2 --hess --parallel 1 > hess.log 2>&1
```

Use [SHA-256 checksums](SHA256SUMS) to verify the archive. The [optical data](../alkene-link-ecd/README.md) have separate inputs, software and replay instructions. No experimental compound or spectrum was measured here.
