# Alkene-linked ring models

The [research note](../../alkene-oriented-ring-linking.md) gives the chemical interpretation and scope. Each parent is a neutral hydrocarbon with two equal-size carbocycles joined by a central double bond. The number in a file name is the number of carbon atoms in **each** ring. The prefix `free` denotes separated carbon polygons within a single covalently connected molecule. The ketone models contain two covalent components.

## Evidence per structure

| File ending | Contents |
|---|---|
| `.start.xyz` | Fully hydrogenated MMFF94-prepared input to unconstrained optimization |
| `.xyz` | GFN2-xTB optimized coordinates in ångströms, including electronic energy and gradient norm |
| `.sdf` | Same optimized coordinates at molfile precision, with the intended bonds |
| `.wbo`, `.vibspectrum` | Wiberg bond orders and harmonic spectrum from the quantum run |
| `.opt.log.gz`, `.hess.log.gz` | Compressed xTB output for the optimization and Hessian, with the local executable path shortened to `xtb` |

Carbon indices in the deposited molfile are consecutive along each ring. Counting from zero, the first cycle starts at 0 and the second starts at *n*. In the parent, atom 0 forms the alkene with atom *n + n/2*. Reflected coordinates need no separate calculation. Negate any one Cartesian coordinate of every atom. [SHA-256 checksums of the deposited inputs and results](SHA256SUMS)

## Reproduce a quantum pair of calculations

From the repository root, with xTB 6.7.1 and its parameter files available, the following runs the linked 16-carbon-ring example in a fresh scratch directory. The other records use the same unrestrained quantum settings, including the two-ketone products.

```sh
case_dir=$(mktemp -d)
cp docs/papers/data/alkene-linked-rings/linked-16.start.xyz "$case_dir/start.xyz"
(
  cd "$case_dir" || exit 1
  export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_STACKSIZE=64M
  xtb start.xyz --gfn 2 --opt tight --parallel 1 >opt.log 2>&1 &&
    grep -q 'GEOMETRY OPTIMIZATION CONVERGED' opt.log &&
    xtb xtbopt.xyz --gfn 2 --hess --parallel 1 >hess.log 2>&1
)
```

The 12-membered ketone rings required gradual relaxation during force-field preparation to prevent the numerical minimizer from passing one strand through the other. The final force-field refinement and both quantum stages were unrestrained. The archived starting geometry is the input *after* preparation. The two product calculations preserve the parent carbon indices and add two oxygen atoms. Neither calculation simulates a cleavage trajectory. Small differences in floating-point arithmetic can affect re-optimization of these flexible rings.

## Verify without running xTB

```sh
python3 tools/alkene_ring_linking.py docs/papers/data/alkene-linked-rings/linked-16.sdf
python3 validation/ring-chronology/check_alkene_ring_linking.py
```

The focused replay uses NumPy and RDKit. It checks the optimization and Hessian energies against the XYZ headers, all frequencies against the Hessian logs, molecular connectivity against both XYZ and Wiberg bond orders, and the signed geometry against a second calculation using solid angles. It also exercises 2,472 carbon-13 placements. No external source approval or universal CIP coverage is implied.
