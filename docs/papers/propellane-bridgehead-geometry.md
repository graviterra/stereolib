# A bond-table permutation changes the reported stereochemistry of an inverted carbon

Four 3D mol files contain exactly the same [1.1.1]propellane coordinates, atom indices, isotope labels and chemical bonds. Only the order of the bond records differs. RDKit reports **RR, RS, SR and SS** at the two bridgeheads. Releases 2024.09.6, 2025.09.6 and 2026.09.3 give identical counts across the 5,040 heavy-bond orders (540 RR, 720 RS, 3,240 SR and 540 SS). In a bicyclo[1.1.1]pentane control, all 40,320 relevant bond-record permutations give the same assignments.

The parent propellane geometry comes from gas-phase electron diffraction. The isotope pattern is a computational test that distinguishes the three otherwise equivalent bridges. The four outputs describe one input geometry. They do not establish four stereoisomers or any experimental assignment to an isotope-labelled product.

[Inspect the unchanged molecule under each bond ordering](data/bridgehead-geometry/bond-order.html)

## What the experimental structures say

Lise and Kenneth Hedberg measured gaseous [1.1.1]propellane and fitted a D₃ₕ structure. The axial C–C separation was 1.596(5) Å and the axial–equatorial C–C distance was 1.525(2) Å. The [NIST CCCBDB Cartesian table](https://cccbdb.nist.gov/expgeom2x.asp?casno=35634107&charge=0) places C2 and C5 at heights +0.7980 and −0.7980 Å, with all three bridging carbons in the plane between them. The table gives coordinates of the fitted structure, with rounding, rather than instantaneous nuclear positions. [Hedberg and Hedberg, *JACS* 107 (1985), 7257–7260](https://doi.org/10.1021/ja00311a004).

In bicyclo[1.1.1]pentane the bridgeheads have **no bond to each other**. Each carries a hydrogen directed outward. For the control we reconstructed D₃ₕ coordinates using the [experimental internal coordinates tabulated by NIST](https://cccbdb.nist.gov/expgeom2x.asp?casno=311751&charge=0). The nonbonded bridgehead separation is 1.874 Å, the bridge C–C bond is 1.557 Å, the C–H length is 1.107 Å, and the methylene H–C–H angle is 111.7°. The XYZ file is our reconstruction from these parameters. The underlying vapor-phase diffraction study was by [Almenningen, Andersen and Nyhus, *Acta Chem. Scand.* 25 (1971), 1217–1223](https://doi.org/10.3891/acta.chem.scand.25-1217). NIST cites the [subsequent normal-coordinate study by Wiberg, Rosenberg and Waddell](https://doi.org/10.1021/j100200a017).

| Geometry | Fourth directly bonded atom at either bridgehead, beyond its three bridge carbons | Barycentric weight of that ligand | Center relative to its four ligands |
|---|---|---:|---|
| [1.1.1]Propellane | Opposite bridgehead carbon | −1 | Outside at both bridgeheads |
| Bicyclo[1.1.1]pentane | Axial hydrogen | 0.937 / (0.937 + 1.107) ≈ 0.4584 | Strictly inside at both bridgeheads |

There is also a coordinate-independent obstruction. Take a signed height above the plane of the three shared bridge carbons. Self-consistency for two neighbouring centers A and B makes the coefficient of B in the ligand tetrahedron of A equal to h(A)/h(B). The corresponding coefficient at B is its reciprocal. Both cannot be strictly between zero and one. If the centers lie on opposite sides of the bridge plane, both coefficients are negative. A center on the plane gives a zero weight or a degenerate tetrahedron at the partner. A collinear bridge triple also precludes a nondegenerate ligand tetrahedron. No deformation can put both bridgeheads strictly inside at once while preserving this adjacency. The argument concerns nuclear coordinates and the chosen bond graph. It does not choose a theory of the unusual central bond.

## Why one omitted neighbour matters

Let L₁,…,L₄ be the four ligand positions in a fixed order and p the central atom. Write D for the determinant with rows (Lᵢ,1). If D is nonzero, p has unique barycentric coefficients λᵢ with sum one. Multilinearity gives

\[
 \det(L_1,\ldots,L_{i-1},p,L_{i+1},\ldots,L_4)=\lambda_i D ,
\]

where each point contributes a row of homogeneous coordinates. Move any omitted ligand to the fourth position. The determinant using the other three bond vectors based at p is precisely the determinant obtained by replacing that omitted ligand with p. Accounting for its position in the original order leaves the sign of λᵢ multiplying the full four-ligand orientation.

At a strictly interior center all four λᵢ are positive. All choices of three neighbours then induce the same tetrahedral parity after the permutation is accounted for. At a nondegenerate exterior center with no zero coefficients, at least one coefficient is negative and at least one is positive. Different omissions can therefore give opposite parities. This is the exact geometric boundary of the three-vector shortcut when all tested volumes are safely above the numerical cutoff. The determinant of the *four ligand positions* still provides a nonzero, permutation-covariant orientation. Whether a particular nomenclature standard adopts that orientation at an inverted site is a separate question.

RDKit’s [pinned 3D perception routine](https://github.com/rdkit/rdkit/blob/Release_2025_09_6/Code/GraphMol/Chirality.cpp#L3446-L3492) reads the first three incident bonds to set a tetrahedral chiral tag from their scalar triple product. The fourth is consulted when the first product is close to zero. Here every possible triple product has magnitude above 2 Å³ in propellane and above 1 Å³ in the control, well outside the routine’s 0.1 cutoff. The subsequent CIP labeler receives the tag already set by this step. No change in ligand priority is needed to explain the output.

## A prediction for every bond-record ordering

We marked one bridge as ¹³CH₂, a second as CD₂, and left the third as CH₂. The input has no wedges or explicit stereochemical tags. The horizontal reflection still fixes all three distinguished bridges and exchanges the two bridgeheads. In this fixed-coordinate model the bridgeheads are therefore symmetry-related opposites. Reporting two capital R labels, or two capital S labels, conflicts with that reflection symmetry. The unmarked parent gives no R/S labels at either bridgehead.

In propellane exactly one barycentric coefficient is negative at each center, the one on the opposite bridgehead. A center switches parity exactly when the shared axial bond is the last of its four incident bonds in the table. It is last at a specified center in one quarter of all permutations, and last at *both* exactly when last among all seven C–C bonds, in one seventh of permutations. The following counts are for bridgeheads in the fixed order C2 then C5.

| Shared bond last at | Fraction of orders | Predicted pair | Observed count out of 5,040 |
|---|---:|---|---:|
| Neither bridgehead | 9/14 | SR | 3,240 |
| C2 only | 3/28 | RR | 540 |
| C5 only | 3/28 | SS | 540 |
| Both bridgeheads | 1/7 | RS | 720 |

The control tests all permutations of the six bridge C–C bonds and the two axial C–H bonds. The other hydrogens do not enter a bridgehead’s incident-bond list. All 8! orders give SR in the control’s atom order, C1 then C5. The four propellane output pairs give **three canonical isomeric SMILES**, as the two mixed pairs describe the same ordinary stereo graph after exchanging the ends. The four 3D files yield a single Standard InChI in the tested pipeline, with ambiguity warnings during conversion. Agreement of that identifier does not validate the individual local assignments.

## Replay

The [evidence directory](data/bridgehead-geometry/) contains the two XYZ files and four V2000 SDF witnesses. The [validation script](../../validation/ring-chronology/check_propellane_bridgeheads.py) checks the reported and reconstructed geometries, exact barycentric signs, all predicted counts, and equality of the four SDF texts after sorting just their bond rows. Run it in an environment with RDKit.

```sh
python3 validation/ring-chronology/check_propellane_bridgeheads.py
```

The graph-only [four-path test](../../tools/tetrahedral_boundary_fans.py) independently reports a three-vertex separator at both propellane bridgeheads and a full boundary fan at both bicyclopentane bridgeheads. The geometric replay then identifies which side of each ligand tetrahedron the experimental model occupies. Neither test assigns an IUPAC name to the hypothetical isotope substitution.
