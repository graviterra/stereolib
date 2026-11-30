"""Replay the PubChem name collision and audit endocyclic E/Z examples in the pinned CIP suite."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import rdkit
from rdkit import Chem

from check_cyclic_alkene import FIXTURES, OPSIN_SHA, ring_side
from random_ring_screen import molfile

SUITE_SHA = "df178635c00b6c41fad820d2609fc4ff18403c63dec4e5c3e1756a6db5858059"


def directional_graph(smiles):
    """Keep the written bond orders and read slash geometry without assigning CIP labels."""
    mol = Chem.MolFromSmiles(smiles, sanitize=False)
    mol.UpdatePropertyCache(strict=False)
    Chem.GetSymmSSSR(mol)
    Chem.SetBondStereoFromDirections(mol)
    return mol


def pubchem_record(path):
    record = json.loads(path.read_text())["Record"]
    if record["RecordNumber"] != 140927347:
        raise ValueError("wrong PubChem CID")
    fields = {}
    stack = list(record["Section"])
    while stack:
        section = stack.pop()
        stack.extend(section.get("Section", []))
        key = section["TOCHeading"]
        if key in {"IUPAC Name", "SMILES", "InChIKey"}:
            info, = section["Information"]
            fields[key] = info["Value"]["StringWithMarkup"][0]["String"]
            if key == "IUPAC Name" and not any("Lexichem TK 2.7.0" in s for s in info["Reference"]):
                raise ValueError("unexpected name provenance")
    return fields


def identity(smiles):
    mol = directional_graph(smiles)
    axis, = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
    return Chem.MolToInchiKey(mol), ring_side(axis)


def check_roundtrip(record, jar):
    fields = pubchem_record(record)
    name = fields["IUPAC Name"]
    if name != "(1Z)-1-octylcyclooctene" or hashlib.sha256(jar.read_bytes()).hexdigest() != OPSIN_SHA:
        raise ValueError("expected the PubChem name and pinned OPSIN 2.10.0 release")
    with TemporaryDirectory() as scratch:
        names, output = (Path(scratch) / x for x in ("names.txt", "opsin.smi"))
        names.write_text(name + "\n" + name.replace("(1Z)", "(1E)") + "\n")
        subprocess.run(["java", "-Xmx384m", "-jar", str(jar.resolve()), "-osmi", str(names), str(output)],
                       check=True, capture_output=True, text=True)
        z, e = [identity(s) for s in output.read_text().splitlines()]
    original = identity(fields["SMILES"])
    if (original != (fields["InChIKey"], "cis") or e != original
            or z != ("APMBXRQHSVYICS-JQIJEIRASA-N", "trans")):
        raise ValueError(f"unexpected name round trip: {original}, {z}, {e}")
    cases = (FIXTURES.parent / "endocyclic-closure" / "cases.jsonl").read_text().splitlines()
    case, = [c for c in map(json.loads, cases) if c["name"] == "exocyclic-003"]
    saved = Chem.MolFromMolBlock(molfile(case, False), removeHs=False)
    Chem.AssignStereochemistryFrom3D(saved, replaceExistingTags=True)
    if Chem.MolToInchiKey(saved) != original[0]:
        raise ValueError("saved Lean witness differs from PubChem geometry or constitution")
    print(f"CID 140927347 and saved geometry: {original}. OPSIN on {name}: {z}. On (1E): {e}.")


def children(atom, parent):
    bonds = [bond for bond in atom.GetBonds() if bond.GetOtherAtomIdx(atom.GetIdx()) != parent]
    if any(b.GetBondType() != Chem.BondType.SINGLE for b in bonds):
        raise ValueError("the simple saturated third-sphere witness does not apply")
    return [b.GetOtherAtom(atom) for b in bonds]


def early_order(mol, end, partner, reference):
    """Either sphere I decides, or the two arms are CH2 groups with one carbon successor each."""
    arms = [a for a in mol.GetAtomWithIdx(end).GetNeighbors() if a.GetIdx() != partner]
    first, second = sorted(arms, key=lambda a: a.GetIdx() != reference)
    if first.GetIdx() != reference:
        raise ValueError("stereo reference is not an exterior neighbor")
    if first.GetAtomicNum() != second.GetAtomicNum():
        return first.GetAtomicNum() > second.GetAtomicNum(), 1
    rows = []
    for atom in (first, second):
        outgoing = children(atom, end)
        if atom.GetAtomicNum() != 6 or sorted(a.GetAtomicNum() for a in outgoing) != [1, 1, 6]:
            raise ValueError("expected two methylene arms")
        carbon, = [a for a in outgoing if a.GetAtomicNum() == 6]
        leaves = children(carbon, atom.GetIdx())
        if len(leaves) != 3 or any(a.GetIdx() in (end, partner) for a in [carbon, *leaves]):
            raise ValueError("third sphere is not an open exterior carbon branch")
        rows.append(sorted((a.GetAtomicNum() for a in leaves), reverse=True))
    if rows[0] == rows[1]:
        raise ValueError("the arms still tie in sphere III")
    return rows[0] > rows[1], 3


def audit_suite(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SUITE_SHA:
        raise ValueError("run validation/fetch-suite.sh for the pinned Hanson–Mayfield corpus")
    spheres = Counter()
    cumulenes = set()
    records = set()
    output = []
    for line in path.read_text().splitlines():
        smiles, name, annotations, *_ = line.split("\t")
        tags = {int(i) - 1: label for i, label in re.findall(r"(\d+)([EZ])\b", annotations)}
        if not tags:
            continue
        mol = directional_graph(smiles)
        explicit = Chem.AddHs(mol)
        for bond in mol.GetBonds():
            if bond.GetBondType() != Chem.BondType.DOUBLE or not bond.IsInRing():
                continue
            p, q = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
            if any(mol.GetAtomWithIdx(i).GetAtomicNum() != 6 for i in (p, q)):
                continue
            if p not in tags and q not in tags:
                continue
            if any(sum(b.GetBondType() == Chem.BondType.DOUBLE for b in mol.GetAtomWithIdx(i).GetBonds()) > 1
                   for i in (p, q)):
                cumulenes.add(name)
                continue
            if p not in tags or q not in tags or tags[p] != tags[q]:
                raise ValueError(f"unexpected suite annotations for {name} at {p+1}, {q+1}")
            ref_p, ref_q = bond.GetStereoAtoms()
            if bond.GetStereo() not in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS):
                raise ValueError(f"missing directional geometry in {name}")
            left, dl = early_order(explicit, p, q, ref_p)
            right, dr = early_order(explicit, q, p, ref_q)
            cis = bond.GetStereo() == Chem.BondStereo.STEREOCIS
            label = "Z" if cis == (left == right) else "E"
            cut = Chem.RWMol(mol)
            cut.RemoveBond(p, q)
            distance = len(Chem.GetShortestPath(cut, p, q)) - 1
            if label != tags[p] or max(dl, dr) >= distance:
                raise ValueError(f"{name} {p+1}={q+1}: {label}, depths {dl}/{dr}, return {distance}")
            records.add(name)
            spheres.update((dl, dr))
            output.append(f"{name}\t{p+1}={q+1}\t{dl}\t{dr}\t{distance}\t{label}")
    if cumulenes != {"VS063", "VS164"}:
        raise ValueError(f"unexpected labelled cumulene records: {cumulenes}")
    if len(records) != 10 or len(output) != 16 or spheres != {1: 29, 3: 3}:
        raise ValueError("unexpected endocyclic E/Z coverage")
    expected = (FIXTURES / "published-endocyclic.tsv").read_text().splitlines()
    if output != expected[1:]:
        raise ValueError("site-level results differ from the source audit")
    print("300 records, 16 labelled noncumulated endocyclic C=C in 10 records. All agree before the opposite carbon.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", required=True, type=Path)
    parser.add_argument("--pubchem-json", type=Path, default=FIXTURES / "pubchem-140927347.json")
    parser.add_argument("--suite", type=Path, required=True, help="locally downloaded SHA-pinned compounds.smi; not distributed")
    args = parser.parse_args()
    if rdkit.__version__ != "2025.09.6":
        parser.error("use RDKit 2025.09.6")
    check_roundtrip(args.pubchem_json, args.opsin_jar)
    audit_suite(args.suite)
