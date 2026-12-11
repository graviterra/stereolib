"""Read mirror-paired ligands beyond Rule 2 and verify the first two auxiliaries."""
import argparse
import csv
from pathlib import Path
import os
from tempfile import TemporaryDirectory

from check_cage_isotope_activation import cage, dodecahedron, prism
from check_hanson_duplicate_history import JAR_SHA256, read_labels
from hashlib import sha256
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler
from alkene_rule1a_reporter import ReporterLimit
from mirror_cage_priority import mirror_cage_priority


def reflect(mol):
    mol = Chem.Mol(mol)
    coords = mol.GetConformer()
    for i in range(mol.GetNumAtoms()):
        x, y, z = coords.GetAtomPosition(i)
        coords.SetAtomPosition(i, (-x, y, z))
    Chem.AssignAtomChiralTagsFromStructure(mol, replaceExistingTags=True)
    return mol


def full_word(mol, n):
    mol = Chem.Mol(mol)
    for a in mol.GetAtoms():
        if a.HasProp("_CIPCode"):
            a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol, maxRecursiveIterations=100_000_000)
    return "".join(a.GetProp("_CIPCode") if a.HasProp("_CIPCode") else "-"
                   for a in list(mol.GetAtoms())[:n])


def run(sdf, jar):
    _, triangle = cage(*prism(3))
    matches = triangle.GetSubstructMatches(triangle, uniquify=False)
    # Choose a root moved by the first map, or any root for the identity.
    root = next((i for i in range(6) if matches[0][i] != i), 0)
    cert = mirror_cage_priority(triangle, root)
    assert cert is not None
    required = matches.index(cert.mirror) + 1
    assert required > 1
    try:
        mirror_cage_priority(triangle, root, max_maps=required - 1)
    except ReporterLimit:
        pass
    else:
        raise AssertionError("A mirror beyond the map budget was accepted")
    assert mirror_cage_priority(triangle, root, max_maps=required) == cert
    expected = {}
    rows = []
    controls = {3: ("rrrrrr", "rRSrSR"), 4: ("--------", "-rsrrs-s"),
                5: ("ssssssssss", "sRRSSsSSRR")}
    with Chem.SDWriter(str(sdf)) as writer:
        for n, words in controls.items():
            _, base = cage(*prism(n))
            for marks, word in enumerate(words):
                for mirrored in (False, True):
                    m = reflect(base) if mirrored else Chem.Mol(base)
                    if marks:
                        m.GetAtomWithIdx(0).SetIsotope(13)
                    name = f"prism-{n}-marks-{marks}-mirror-{int(mirrored)}"
                    m.SetProp("_Name", name)
                    writer.write(m)
                    letters = word.translate(str.maketrans("RS","SR")) if mirrored else word
                    assert full_word(m, 2*n) == letters
                    expected[name] = " ".join(f"{i+1}{v}" for i,v in enumerate(letters) if v != "-")
                    for i, letter in enumerate(letters):
                        result = mirror_cage_priority(m, i)
                        if result is None:
                            assert letter not in "rs", (name, i, letter)
                        else:
                            assert result.descriptor == letter, (name, i, letter)
                            rows.append(record(name, result))
    if jar:
        if sha256(Path(jar).read_bytes()).hexdigest() != JAR_SHA256:
            raise ValueError("Expected the pinned Centres 1.0 release jar")
        assert read_labels(str(jar), sdf, len(expected)) == expected
    graph, base = cage(*dodecahedron())
    base.GetAtomWithIdx(0).SetIsotope(13)
    for name, mol, perm, sample in (
            ("dodecahedron", base, None, (8,9,10,17,18,19)),
            ("dodecahedron-mirror", reflect(base), None, (8,17)),
            ("dodecahedron-reindexed", Chem.RenumberAtoms(base, list(reversed(range(40)))),
             list(reversed(range(40))), (8,17))):
        for original in sample:
            i = original if perm is None else perm.index(original)
            result = mirror_cage_priority(mol, i)
            length = len(Chem.GetShortestPath(graph, 0, original))-1
            assert result and result.descriptor == {1:"r",4:"s"}[length]
            rows.append(record(name, result))
    # Both axis sites retain three equivalent carbon ligands through the prefix.
    for i in (0,7):
        assert mirror_cage_priority(base, i) is None
    return rows


def record(name, result):
    def render(order):
        return ",".join(map(str,order))
    senior, junior = result.entries
    return (name, result.root, senior.atom, render(senior.order), junior.atom, render(junior.order),
            render(result.order), result.descriptor, render(result.mirror))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--structures", type=Path, help="write small prism controls and mirrors to SDF")
    p.add_argument("--centres-jar", type=Path, default=os.environ.get("CENTRES_JAR"))
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    with TemporaryDirectory() as temp:
        rows = run(args.structures or Path(temp)/"prisms.sdf", args.centres_jar)
    if args.output:
        with args.output.open("w", newline="") as out:
            w = csv.writer(out, delimiter="\t", lineterminator="\n")
            w.writerow(("case","root","R_entry","R_entry_order","S_entry","S_entry_order",
                        "root_order","descriptor","frame_reversing_image"))
            w.writerows(rows)
    print(f"{len(rows)} mirror certificates verified; full RDKit {rdBase.rdkitVersion} read 12 controls"
          + ("; Centres 1.0 agreed at every atom." if args.centres_jar else "."))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
