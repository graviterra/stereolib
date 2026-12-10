# One carbon–carbon bond changes two R assignments to S

Two independently registered hydrocarbons provide a small test. Start with [(3R,4R)-3,4-dimethylhexane, PubChem CID 14974679](https://pubchem.ncbi.nlm.nih.gov/compound/14974679). Join its two methyl substituents with a single bond, removing one implicit hydrogen from each to preserve ordinary carbon valence. The fixed-coordinate product is [trans-(1S,2S)-1,2-diethylcyclobutane, PubChem CID 59469669](https://pubchem.ncbi.nlm.nih.gov/compound/59469669).

At either stereocentre, the bond to the other stereocentre comes first in both graphs. Its carbon bears C,C,H after the incoming bond is excluded. In the open graph the ethyl arm sees C,H,H, and methyl sees H,H,H. In the closed graph the new ring methylene and the ethyl methylene both see C,H,H. One sphere farther out the former sees another methylene attached to C,H,H, whereas the ethyl terminus sees H,H,H. This interchanges just the second and third ligands at each centre. Hydrogen remains last.

The [integer coordinate witness](c8-geometry.json) fixes all eight heavy atoms and the individual H at each stereocentre. The other hydrogens are counted by valence. Using the common ordering (other stereocentre, ethyl carbon, methyl-derived carbon, H), the determinant of the first three ligand positions relative to the fourth is −32 at each centre in both graphs. Ordering by CIP instead gives −32,−32 in the open graph and +32,+32 in the closed graph. The two ethyl groups lie on opposite sides of the plane of the model ring. The coordinates establish a stereochemical construction. They are not experimentally measured geometries and do not imply a reaction or an energy-accessible pathway.

The stored [open](c8-pubchem-14974679.json) and [closed](c8-pubchem-59469669.json) PubChem PUG REST responses were retrieved by complete stereochemical InChIKey. The public records and the structures perceived directly from the coordinates agree in canonical isomeric SMILES and Standard InChIKey. OPSIN 2.10.0 separately reproduces both, including the exact PubChem name with the additional trans prefix. The closure connects carbon atoms only and involves no isotope substitution.

Run the [checker](../../../../tools/verify_c8_closure_geometry.py) in an RDKit-enabled environment from the repository root.

```shell
python3 tools/verify_c8_closure_geometry.py
python3 tools/verify_c8_closure_geometry.py --opsin-jar /path/to/opsin-2.10.0-jar-with-dependencies.jar
```

To regenerate the [parser outputs](c8-opsin.smi) separately, run OPSIN with `-osmi` on [these three name strings](c8-names.txt). The second input omits the redundant trans prefix from the name of the closed graph. The optional checker invocation compares the three new outputs against the deposit and verifies the jar's SHA-256 digest. Fresh PubChem property responses can be obtained from the [open record](https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/inchikey/RNTWWGNZUXGTAX-HTQZYQBOSA-N/property/Title,MolecularFormula,SMILES,InChIKey,IUPACName/JSON) and [closed record](https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/inchikey/SXWCZDYKTCYCIC-YUMQZZPRSA-N/property/Title,MolecularFormula,SMILES,InChIKey,IUPACName/JSON).
