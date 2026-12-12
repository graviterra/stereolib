# Measured dinuclear helicates and mesocates

Zhan Zhang and David Dolphin isolated triple-stranded helicates and mesocates from an α-free bis(dipyrromethene) ligand with either Fe(III) or Co(III). The four files here are losslessly compressed copies of their public crystal structures in the Crystallography Open Database. Each CIF identifies the paper, the original RSC supplementary file `b913231g.txt` and its source block. The COD header records the contributors' public-domain dedication. [Zhang & Dolphin, *Chemical Communications* (2009), 6931–6933](https://doi.org/10.1039/B913231G).

| Original block | COD crystal structure | Space group | Metal separation (Å) | Relative metal hands |
|---|---|---|---:|---|
| FeHex | [7105037](https://www.crystallography.net/cod/7105037.html) | P −1 | 7.96476 | Same |
| FeMeso | [7105038](https://www.crystallography.net/cod/7105038.html) | P 6₃/m | 8.14010 | Opposite |
| CoHex | [7105039](https://www.crystallography.net/cod/7105039.html) | P −1 | 7.81726 | Same |
| CoMeso | [7105040](https://www.crystallography.net/cod/7105040.html) | P 6₃/m | 8.13813 | Opposite |

The replay expands each unit cell using the deposited symmetry operators, retaining the major position of disordered carbon sites. All nitrogen donors and metals have full occupancy. Interatomic distances recover six separate organic strands per unit cell, each with 27 carbons, four nitrogens and 34 covalent bonds. Shortest paths inside each strand recover its two dipyrrin donor pairs, each four covalent bonds apart. Metal–nitrogen distances independently recover the same pairs. Consistent lattice translations around every bond cycle verify that three strands connect each pair of physical metal atoms in a finite molecule.

The sign of the skew-line measure at a metal is unanimous for its three comparisons. Reflection reverses both metal signs, preserving their relative hand. Both hexagonal mesocate structures include symmetry-generated donor atoms at each metal. Both triclinic helicate structures include an inversion-related molecule of opposite hand. The calculations evaluate the refined coordinate estimates in ångströms. The four decompressed SHA-256 digests are pinned in the checker. [Coordinate replay](../check_dinuclear_helicate_structure.py).
