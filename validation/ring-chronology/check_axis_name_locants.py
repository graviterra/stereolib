"""Replay von Baeyer names, OPSIN stereo attempts and carrier geometry of the isotope cages.

Requires Java, an OPSIN command-line jar, and Python with RDKit. Outputs use one-based
parent locants and one-based MOL atom rows. Run without Python's -O option.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from xml.etree import ElementTree

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdinchi

NAMES = {
    4: "(1S,7S,13S,19S)-(25-13C)-2,8,14,20-tetraoxatetracyclo[17.5.2.0^7,26.0^13,25]hexacos-25-ene",
    8: "(1S,11S,21S,31S)-(41-13C)-2,12,22,32-tetraoxatetracyclo[29.9.2.0^11,42.0^21,41]dotetracont-41-ene",
}
N4_REFERENCE = "C1CC[C@@H]2OCCCC[C@@H]3OCCCC[C@@H]4OCCCC[C@H](OC1)C3=[13C]42"
CML = "{http://www.xml-cml.org/schema}"


def opsin(jar, folder, mode, names, fmt):
    """Keep exact inputs, raw machine output and per-name diagnostics."""
    source = folder / f"{mode}-names.txt"
    source.write_text("\n".join(names) + "\n")
    result = folder / f"{mode}.{fmt}"
    args = ["java", "-jar", str(jar)]
    if mode == "permissive":
        args.append("--allowUninterpretableStereo")
    run = subprocess.run([*args, "-o" + fmt, str(source), str(result)],
                         capture_output=True, text=True, check=True)
    (folder / f"{mode}-{fmt}.stderr").write_text(run.stderr)
    return result


def cml_graph(molecule, n, isotope_locants):
    """Construct the heavy graph from bonds; use only explicit CML labels for numbering."""
    graph = Chem.RWMol()
    ids, locants = {}, {}
    for node in molecule.findall(f"{CML}atomArray/{CML}atom"):
        symbol = node.attrib["elementType"]
        if symbol == "H":
            continue
        atom = Chem.Atom(symbol)
        atom.SetIsotope(int(node.get("isotopeNumber", 0)))
        atom.SetFormalCharge(int(node.get("formalCharge", 0)))
        idx = graph.AddAtom(atom)
        ids[node.attrib["id"]] = idx
        labels = [e.attrib["value"] for e in node.findall(CML + "label")
                  if e.get("dictRef") == "cmlDict:locant" and e.attrib["value"].isdigit()]
        assert len(labels) == 1 and int(labels[0]) not in locants
        locants[int(labels[0])] = idx
    for node in molecule.findall(f"{CML}bondArray/{CML}bond"):
        first, second = node.attrib["atomRefs2"].split()
        if first in ids and second in ids:
            order = {"S": Chem.BondType.SINGLE, "D": Chem.BondType.DOUBLE}[node.attrib["order"]]
            graph.AddBond(ids[first], ids[second], order)
    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    verify_numbered_cage(mol, locants, n, isotope_locants)
    return mol, locants


def verify_numbered_cage(mol, locants, n, isotope_locants):
    """Check the constitutional formula with each atom identified by its parent locant."""
    spacing = n + 2  # CH port, O, then n methylenes
    rim_size = 4 * spacing
    hub = rim_size + 1
    assert set(locants) == set(range(1, hub + 2)), "Incorrect parent locants"
    assert len(locants) == mol.GetNumAtoms() and len(set(locants.values())) == len(locants)
    oxygens = set(range(2, rim_size + 1, spacing))
    for k, idx in locants.items():
        atom = mol.GetAtomWithIdx(idx)
        expected = ("O" if k in oxygens else "C", 13 if k in isotope_locants else 0, 0)
        actual = (atom.GetSymbol(), atom.GetIsotope(), atom.GetFormalCharge())
        assert actual == expected, f"Locant {k}: expected {expected}, found {actual}"

    # Every rim edge joins consecutive locants, including the closure rim_size--1.
    expected_bonds = {(k, k + 1): Chem.BondType.SINGLE for k in range(1, rim_size)}
    expected_bonds[1, rim_size] = Chem.BondType.SINGLE
    for i in range(4):
        expected_bonds[1 + i * spacing, hub + i % 2] = Chem.BondType.SINGLE
    expected_bonds[hub, hub + 1] = Chem.BondType.DOUBLE
    by_index = {idx: k for k, idx in locants.items()}
    actual_bonds = {
        tuple(sorted((by_index[b.GetBeginAtomIdx()], by_index[b.GetEndAtomIdx()]))): b.GetBondType()
        for b in mol.GetBonds()
    }
    assert actual_bonds == expected_bonds, "Incorrect bonds between parent locants"


def all_maps(target, query, chiral, expected=2):
    assert (target.GetNumAtoms(), target.GetNumBonds()) == (query.GetNumAtoms(), query.GetNumBonds())
    # Request one extra mapping to detect a larger automorphism group.
    matches = target.GetSubstructMatches(query, uniquify=False, useChirality=chiral, maxMatches=expected + 1)
    assert len(matches) == expected, matches
    for match in matches:
        for atom in query.GetAtoms():
            other = target.GetAtomWithIdx(match[atom.GetIdx()])
            assert (atom.GetIsotope(), atom.GetFormalCharge()) == (other.GetIsotope(), other.GetFormalCharge())
    return matches


def four_s(mol):
    for atom in mol.GetAtoms():
        atom.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    sites = {a.GetIdx() for a in mol.GetAtoms() if a.HasProp("_CIPCode")}
    assert len(sites) == 4 and all(mol.GetAtomWithIdx(i).GetProp("_CIPCode") == "S" for i in sites)
    return sites


def difference(left, right):
    return tuple(a - b for a, b in zip(left, right))


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def model_maps(block, cml, locants, parsed, relation):
    full = Chem.MolFromMolBlock(block, removeHs=False)
    for atom in full.GetAtoms():
        atom.SetIntProp("molRow", atom.GetIdx() + 1)
    model = Chem.RemoveHs(full)
    all_maps(model, parsed, chiral=True)
    sites = four_s(model)
    # Four-decimal V2000 coordinates give exact signed integers in units of 10^-4 A.
    points = [tuple(round(v * 10000) for v in p) for p in model.GetConformer().GetPositions()]
    records = []
    for match in all_maps(model, cml, chiral=False):
        mapped = {loc: match[i] for loc, i in locants.items()}
        assert {mapped[k] for k in (1, 11, 21, 31)} == sites
        axis = difference(points[mapped[42]], points[mapped[41]])
        numerators = {}
        for left, right in ((1, 11), (21, 31), (1, 31), (21, 11)):
            a = difference(points[mapped[left]], points[mapped[41]])
            b = difference(points[mapped[right]], points[mapped[42]])
            num = dot(axis, axis) * dot(a, b) - dot(a, axis) * dot(b, axis)
            expected_same = (relation == "cis") == ((left, right) in ((1, 11), (21, 31)))
            assert num != 0 and (num > 0) == expected_same, (left, right, num)
            numerators[f"{left}-41=42-{right}"] = num
        records.append({
            "mol_rows_in_parent_locant_order": [
                model.GetAtomWithIdx(mapped[k]).GetIntProp("molRow") for k in sorted(mapped)
            ],
            "projected_ray_numerators": numerators,
        })
    return records


def read_directions(text):
    # The ordinary SMILES stereo-cleaning pass can discard the parent pairing.
    mol = Chem.MolFromSmiles(text, sanitize=False)
    Chem.SanitizeMol(mol)
    Chem.SetBondStereoFromDirections(mol)
    focus, = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
    assert focus.GetStereo() in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS)
    return mol, focus


def inchi(result):
    identifier, status, warning, _, _ = result
    assert status == 0 and identifier.startswith("InChI=1S/"), warning
    return identifier


def double_label_experiment(args, report):
    cases = []
    for n, base in NAMES.items():
        hub = 4 * (n + 2) + 1
        for enriched in (hub, hub + 1):
            for requested in ("E", "Z"):
                name = base.replace(")-(", f",{hub}{requested})-(", 1)
                name = name.replace(f"({hub}-13C)", f"(1,{enriched}-13C2)")
                cases.append((n, hub, enriched, requested, name))
    names = [case[-1] for case in cases]
    cml = opsin(args.opsin, args.export, "strict-double", names, "cml")
    molecules = ElementTree.parse(cml).getroot().findall(CML + "molecule")
    smiles = opsin(args.opsin, args.export, "strict-double", names, "smi").read_text().splitlines()
    assert [m.findtext(CML + "name") for m in molecules] == names
    assert not (args.export / "strict-double-smi.stderr").read_text().strip()

    # Directional n=4 records quoted from the archive's stock-readings.tsv
    # (ether, hub 13C, modern writer). n=8 references use native MOL-block input.
    references = {4: {}, 8: {}}
    for relation, suffix in (("cis", r"\42"), ("trans", "/42")):
        literal = N4_REFERENCE.replace(")C3=", ")/C3=").replace("]42", "]" + suffix)
        mol, _ = read_directions(literal)
        references[4][relation] = inchi(rdinchi.MolToInchi(mol))
        report["families"][4].setdefault("directional_references", {})[relation] = literal
        model = (args.models / f"hub-13C-{relation}.mol").read_text()
        references[8][relation] = inchi(rdinchi.MolBlockToInchi(model))
    for n, pair in references.items():
        assert len(set(pair.values())) == 2
        report["families"][n]["source_standard_inchis"] = pair

    for (n, hub, enriched, requested, name), record, text in zip(cases, molecules, smiles, strict=True):
        mol, focus = read_directions(text)
        graph, locants = cml_graph(record, n, {1, enriched})
        match, = all_maps(mol, graph, chiral=False, expected=1)
        port = mol.GetAtomWithIdx(match[locants[1]])
        labelled_hub = mol.GetAtomWithIdx(match[locants[enriched]])
        isotopes = {(a.GetIdx(), a.GetAtomicNum(), a.GetIsotope()) for a in mol.GetAtoms() if a.GetIsotope()}
        assert isotopes == {(a.GetIdx(), 6, 13) for a in (port, labelled_hub)}
        assert set((focus.GetBeginAtomIdx(), focus.GetEndAtomIdx())) == {match[locants[hub]], match[locants[hub+1]]}
        # Compute CIP on a copy, preserving the original drawing for InChI.
        ranked = Chem.Mol(mol)
        sites = four_s(ranked)
        port_locants = list(range(1, hub, n + 2))
        assert sites == {match[locants[k]] for k in port_locants}
        cip = ranked.GetBondWithIdx(focus.GetIdx()).GetProp("_CIPCode")
        assert cip == requested
        original = inchi(rdinchi.MolToInchi(mol))
        stereo_atoms = tuple(focus.GetStereoAtoms())
        stereo = focus.GetStereo()
        port.SetIsotope(0)
        assert labelled_hub.GetIsotope() == 13
        assert tuple(focus.GetStereoAtoms()) == stereo_atoms and focus.GetStereo() == stereo
        erased = inchi(rdinchi.MolToInchi(mol))
        relation = "cis" if (enriched == hub) == (requested == "E") else "trans"
        assert erased == references[n][relation], (name, relation)
        report["families"][n].setdefault("port_isotope_deletions", []).append({
            "name": name, "strict_smiles": text, "labelled_locants": [1, enriched],
            "four_S_locants": port_locants, "doubly_labelled_focus_CIP": cip,
            "doubly_labelled_standard_inchi": original,
            "doubly_labelled_inchikey": rdinchi.InchiToInchiKey(original),
            "deleted_isotope_locant": 1, "source_relation_after_deletion": relation,
            "after_deletion_standard_inchi": erased,
            "after_deletion_inchikey": rdinchi.InchiToInchiKey(erased),
        })
    for family in report["families"].values():
        trials = family["port_isotope_deletions"]
        assert len({r["doubly_labelled_standard_inchi"] for r in trials}) == 4


def main(args):
    folder = args.export
    folder.mkdir(exist_ok=True, parents=True)
    names = {}
    for n, base in NAMES.items():
        hub = 4 * (n + 2) + 1
        names[n] = [base, *(base.replace(")-(", f",{hub}{d})-(", 1) for d in ("E", "Z"))]
    inputs = [s for group in names.values() for s in group]
    strict_cml = opsin(args.opsin, folder, "strict", inputs, "cml")
    molecules = ElementTree.parse(strict_cml).getroot().findall(CML + "molecule")
    assert [m.findtext(CML + "name") for m in molecules] == inputs
    strict = opsin(args.opsin, folder, "strict", inputs, "smi").read_text().splitlines()
    loose = opsin(args.opsin, folder, "permissive", inputs, "smi").read_text().splitlines()
    assert len(strict) == len(loose) == len(inputs)
    diagnostics = (folder / "permissive-smi.stderr").read_text()
    strict_errors = (folder / "strict-smi.stderr").read_text()
    report = {"opsin_jar_sha256": hashlib.sha256(args.opsin.read_bytes()).hexdigest(),
              "rdkit_version": rdBase.rdkitVersion, "families": {}}
    for i, (n, (name, e_name, z_name)) in enumerate(names.items()):
        offset = 3 * i
        hub = 4 * (n + 2) + 1
        base, e, z = strict[offset:offset + 3]
        assert base and not e and not z, "Expected two strict OPSIN rejections"
        assert all(m.find(CML + "atomArray") is None for m in molecules[offset+1:offset+3])
        assert loose[offset:offset+3] == [base] * 3
        for tag in ("E", "Z"):
            message = f'<stereoChemistry locant="{hub}" type="EorZ" value="{tag}">{hub}{tag}</stereoChemistry>'
            assert message in strict_errors
            assert any("STEREOCHEMISTRY_IGNORED" in line and message in line
                       for line in diagnostics.splitlines())
        parsed = Chem.MolFromSmiles(base)
        four_s(parsed)
        focus, = [b for b in parsed.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
        assert focus.GetStereo() == Chem.BondStereo.STEREONONE
        cml, locants = cml_graph(molecules[offset], n, {hub})
        all_maps(parsed, cml, chiral=False)
        entry = {"partial_name": name, "strict_smiles": base,
                 "strictly_rejected_names": [e_name, z_name],
                 "permissive_E_and_Z_equal_partial_smiles": True,
                 "permissive_focus_stereo": str(focus.GetStereo())}
        if n == 4:
            ref = Chem.MolFromSmiles(N4_REFERENCE)
            entry["reference_smiles"] = N4_REFERENCE
            entry["chiral_reference_maps"] = len(all_maps(ref, parsed, chiral=True))
        else:
            for label in ("cis", "trans"):
                path = args.models / f"hub-13C-{label}.mol"
                entry[path.name] = model_maps(path.read_text(), cml, locants, parsed, label)
        report["families"][n] = entry
    double_label_experiment(args, report)
    report["inchi_version"] = rdinchi.GetInchiVersion()
    receipt = folder / "name-locants.json"
    receipt.write_text(json.dumps(report, indent=2) + "\n")
    print(receipt)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin", type=Path, required=True, help="OPSIN command-line jar (tested 2.10.0)")
    parser.add_argument("--models", type=Path, required=True, help="Directory holding both n=8 V2000 files")
    parser.add_argument("--export", type=Path, required=True, help="Directory for raw outputs and JSON receipt")
    main(parser.parse_args())
