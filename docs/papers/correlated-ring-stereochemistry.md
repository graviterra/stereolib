# Which stereocenter carries the threaded ring?

Two mirror-image models of C₅₀H₉₆F₂ have the same ordinary R,S assignment and the same full heavy-atom embedding when tetrahedral configurations are forgotten. The mirror forms can nevertheless be distinguished unambiguously. **Follow the threaded ring to the adjacent fluorinated carbon. It is S in one model and R in the other.**

![Heavy-atom projections of the optimized assembly and its mirror. The blue guest ring threads the host ring attached to S on the left and R on the right.](data/correlated-ring-stereo/correlation.svg)

## Two models with the same separate descriptions

Start with meso-1,2-dicyclohexadecyl-1,2-difluoroethane. Each end of the CHF–CHF tether bears a sixteen-membered carbon ring. A third cyclohexadecane ring passes through just one of the first two, giving a Hopf link at that end. The two parts of the assembly are chemically disconnected. Both are achiral as free covalent structures.

A neutral, closed-shell, unrestrained GFN2-xTB optimization of one assembly converged at −165.4150223 Eh. All 438 internal harmonic frequencies are positive, with the lowest at 7.20 cm⁻¹. This supports a local minimum at this level of theory. Reflecting all coordinates makes its mirror. The two SDFs recover the same canonical isomeric SMILES and the same full Standard InChI, with key `VGNQQRJZQGDGNN-SVDAGORYSA-N`. Independent perception from the optimized XYZ and all Wiberg bond orders above 0.3 each reproduce the 149 intended bonds. The controls and coordinates are in the [evidence directory](data/correlated-ring-stereo).

| Observable | Optimized model | Mirror |
|---|---|---|
| Local configurations after allowing end exchange | R, S | R, S |
| Absolute linking numbers of each host ring with the guest, sorted separately | 0, 1 | 0, 1 |
| Local configuration at the threaded end | **S** | **R** |
| Local configuration at the unthreaded end | R | S |

The ordinary priorities at either center are F, the other CHF carbon, the attached ring CH, then H. The first carbon ligand carries F, C, H and the second carries C, C, H. Signed volumes computed from the four ordered ligand positions agree with RDKit's CIP labels. The linking numbers come from integer signed crossing counts on regular projections of the three carbon polygons. Their absolute values are independent of the arbitrary traversal directions.

## Why forgetting the correspondence loses an enantiomer pair

A graph exchange can send each R center to R and each S center to S. That exchange takes the guest-linked ring to the unlinked ring. The exchange is therefore impossible for the actual assembly. A map taking threaded ring to threaded ring sends S to R instead. Since the guest is the only separate component, and every host ring is incident to a unique CHF center, there is no third assignment of the two ends to consider. No deformation that preserves the bond graph, disjoint rings and fixed tetrahedral configurations can interconvert this pair. Reflection produces the second model exactly, so they are enantiomers under these conditions.

There is a stronger control than agreement of linking numbers. In the idealized seed, all host carbon positions are in the horizontal plane. The unmarked guest occupies a vertical plane. Reflect in the horizontal plane, then reverse the guest atom numbering. Only the two F positions differ. Linear motion taking both F atoms to their reflected positions gives an explicit path of embedded heavy-atom graphs. On this path both tetrahedral centers may pass through planar configurations. A second explicit interpolation joins this seed to the full-decimal optimized structure. For each path the replay certifies all **1,378 pairs of heavy-atom bonds** over the *entire* interval. Concatenating the paths and reflecting the second one gives a deformation between the optimized heavy-atom embedding and its mirror when tetrahedral configuration is forgotten. This is a mathematical control. It does not describe a feasible chemical inversion.

## A complete test on a finite family

Give either ordinary configuration to each CHF center and put the guest through either ring. This gives eight numbered standard constructions. At each end record the pair (R or S, absolute linking number). The unordered collection of the two pairs completely classifies these eight constructions up to a common end exchange.

Necessity follows because a map preserving configuration and threading carries paired observations together. For sufficiency, equal collections match the two ends either by identity or by exchange. For the standard polygons the required exchange is realized by a proper half-turn about the y axis. The replay recovers the actual atom permutation from transformed coordinates and checks every bond. Thus each class has two numbered constructions. The four classes are RR, SS, R-at-threaded/S-at-free and S-at-threaded/R-at-free. Counting the tetrahedral and threading records separately gives only three classes. Completeness here concerns these standard constructions and configuration-preserving deformations of them. Additional knotting or entanglement would enlarge the problem.

The general lesson is short. If an atom correspondence is used to compare two ordinary assignments and a second correspondence to compare their embeddings, check that **one and the same correspondence works for both**. The present example shows that keeping even the entire bare spatial graph separately from the complete ordinary stereo graph can lose information.

## Relation to earlier work and scope

Mechanical desymmetrization and interplay between covalent and mechanical stereochemistry are established. Jamieson, Modicom and Goldup discuss how localizing a mechanically bonded ring over one of two enantiotopic groups can desymmetrize a covalent component, and how relative motion can sometimes exchange the resulting forms. [*Chirality in rotaxanes and catenanes*, Chem. Soc. Rev. 2018, 47, 5266–5311](https://doi.org/10.1039/C8CS00097B). Here the fluorinated stereocenters already have ordinary R and S configurations. The threaded component cannot move onto the opposite ring while preserving the pairwise linking numbers. The result is an explicit counterexample for independently canonicalizing two records. We do not claim discovery of mechanical chirality or synthesis of this particular assembly.

## Replay

The [reader and standard polygon generator](../../tools/correlated_ring_stereo.py) and [validation script](../../validation/ring-chronology/check_correlated_ring_stereo.py) use RDKit. From the repository root run the following command in an environment with RDKit installed.

```sh
python3 validation/ring-chronology/check_correlated_ring_stereo.py
```

The `seed.sdf` gives the ideal heavy-atom polygons. After adding hydrogens, MMFF94 relaxation included intercomponent interactions and ended without restraints. One tetrahedron inverted during relaxation of the crude initial geometry. Its F and H were exchanged and the requested R,S configuration verified after a second free minimization. The resulting `mmff.xyz` is the actual GFN2 input. An independent calculation can run `xtb mmff.xyz --gfn 2 --opt tight` with xTB 6.7.1. The archived `xtbopt.xyz` contains full-decimal coordinates. The separate `xtb xtbopt.xyz --gfn 2 --hess` run produced `vibspectrum` and `hess.log.gz`. `threaded.sdf` and `mirror.sdf` store the same pair to four decimal places. The mirror follows exactly by symmetry and does not constitute a second optimization. No synthesis, separation or measured spectrum is reported.
