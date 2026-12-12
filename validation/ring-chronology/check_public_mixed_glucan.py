"""Compare cycloalternan, a linkage-order isomer and both mirrors with OPSIN.

The raw PubChem response is from
https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/cid/11686063/property/Title,IUPACName,SMILES,InChI,InChIKey,MolecularFormula/JSON .
The alternating O3 and O6 linkages were measured by X-ray diffraction
(https://doi.org/10.1016/S0008-6215(00)00212-3).
The O3,O3,O6,O6 isomer and both L structures are constructed controls.
"""

import argparse
import csv
import json
from pathlib import Path

from check_cyclic_glucan_names import ROOT, Case, read_names
from check_glucopyranose_tree_cip import network_molecule
from check_mixed_cyclic_hexopyranose_names import cycle_sizes
from mixed_cyclic_hexopyranose_name import mixed_cycle_name
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

FIXTURE = ROOT / "docs/papers/data/cyclic-glucan-names/pubchem-cycloalternan.json"
HISTOGRAM = {6: 4, 18: 1, 20: 4, 22: 6, 24: 4, 26: 1}


def modeled_case(slots, hand):
    edges = [((i - 1) % 4, i, slot) for i, slot in enumerate(slots)]
    flips = [(i, j) for i in range(4) for j in range(1, 6)] if hand == "L" else []
    mol, ids = network_molecule(4, edges, flips, ())
    rdCIPLabeler.AssignCIPLabels(mol)
    words = tuple(
        "".join(
            mol.GetAtomWithIdx(ids[i, 6 - j]).GetProp("_CIPCode") for j in range(1, 6)
        )
        for i in range(4)
    )
    return Case("".join(map(str, slots)), hand * 4, mixed_cycle_name(slots, words), mol)


def check_pair(d_record, l_record):
    mirror = Chem.Mol(d_record.molecule)
    for atom in mirror.GetAtoms():
        if atom.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED:
            assert atom.InvertChirality()
    assert Chem.MolToSmiles(mirror) == Chem.MolToSmiles(l_record.molecule)
    assert not d_record.molecule.HasSubstructMatch(l_record.molecule, useChirality=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", required=True, type=Path)
    parser.add_argument("--export", type=Path, help="write a result TSV to this file")
    args = parser.parse_args()
    (public,) = json.loads(FIXTURE.read_text())["PropertyTable"]["Properties"]
    assert public["CID"] == 11686063
    deposited = Chem.MolFromSmiles(public["SMILES"])
    assert Chem.MolToInchi(deposited) == public["InChI"]
    assert Chem.MolToInchiKey(deposited) == public["InChIKey"]
    assert rdMolDescriptors.CalcMolFormula(deposited) == public["MolecularFormula"]
    cases = [Case("PubChem-11686063", public["Title"], public["IUPACName"], deposited)]
    for slots in [(3, 6, 3, 6), (3, 3, 6, 6)]:
        pair = [modeled_case(slots, hand) for hand in ("D", "L")]
        check_pair(*pair)
        cases.extend(pair)
    assert Chem.MolToSmiles(cases[1].molecule) == Chem.MolToSmiles(deposited)
    assert cases[1].name.replace("^", "") == public["IUPACName"]
    # Connectivity alone separates the two linkage orders.
    assert not deposited.HasSubstructMatch(cases[3].molecule, useChirality=False)
    assert len({Chem.MolToSmiles(c.molecule) for c in cases[1:]}) == 4

    observed = read_names(args.opsin_jar, cases)
    rows = []
    for case in cases:
        result = Chem.MolFromSmiles(observed[case.name])
        canonical = Chem.MolToSmiles(case.molecule)
        assert result is not None and Chem.MolToSmiles(result) == canonical, case.label
        assert cycle_sizes(result) == HISTOGRAM, case.label
        rows.append(
            (
                case.label,
                case.configuration,
                case.name,
                Chem.MolToInchiKey(result),
                canonical,
                json.dumps(HISTOGRAM, sort_keys=True),
            )
        )
    if args.export:
        with args.export.open("w", encoding="utf-8", newline="") as stream:
            table = csv.writer(stream, delimiter="\t", lineterminator="\n")
            table.writerow(
                (
                    "case",
                    "configuration",
                    "name",
                    "InChIKey",
                    "isomeric_smiles",
                    "simple_cycle_lengths",
                )
            )
            table.writerows(rows)
    print(
        "OPSIN 2.10.0 recovered deposited cycloalternan and all four distinct modeled "
        "stereographs. Both linkage orders and their enantiomers have the same 20 simple cycles by length."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
