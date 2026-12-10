"""Trace both C=C orders on the isotope derivatives from the asymmetric census disagreements.

Each explicit atom, bond, and stereo reference in input.tsv uses the original
census numbering. Only the direction of bond zero and its paired references
change on reversal. STEREOCIS and STEREOTRANS are literal input records.
The Java trace shows the children of the opposite focus atom reached through
the indicated shared 13C. Child indices suffixed r/b are ring/bond duplicates.
Each *_rows column gives the first unequal child atomic-number lists at the
reported sphere, with the path through the marked carrier listed first.
"""

import argparse
import csv
from io import StringIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase

from check_alkene_pairing_search import census
from check_cage_tree_rankings import CENTRES_SHA256
from check_figure14_regeneration import pinned
from check_two_ring_alkene_hands import observed, stock_row
from alkene_isotope_reference import isotope_reference
from polycyclic_alkene_priority import read


def reverse_axis(mol):
    """Retain every atom index and bond position, reversing just the literal C=C."""
    rw = Chem.RWMol()
    for atom in mol.GetAtoms():
        rw.AddAtom(atom)
    for bond in mol.GetBonds():
        u, v = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        if bond.GetIdx() == 0:
            u, v = v, u
        rw.AddBond(u, v, bond.GetBondType())
    result = rw.GetMol()
    Chem.SanitizeMol(result)
    original = mol.GetBondWithIdx(0)
    reverse = result.GetBondWithIdx(0)
    reverse.SetStereoAtoms(*reversed(original.GetStereoAtoms()))
    reverse.SetStereo(original.GetStereo())
    return result


def run(census_tsv, centres, folder):
    centres = pinned(centres.resolve(), CENTRES_SHA256)
    with census_tsv.open() as stream:
        selected = {(r["skeleton"], r["references_cis"] == "True"): r
                    for r in csv.DictReader(stream, delimiter="\t")
                    if r["reader"] != r["RDKit"] and not r["symmetry_forced"]}
    assert len(selected) == 18
    frames = StringIO()
    expected = {}

    def visit(mol):
        name = Chem.MolToSmiles(Chem.RemoveHs(mol))
        if (name, True) not in selected:
            return
        focus = mol.GetBondWithIdx(0)
        ends = (focus.GetBeginAtomIdx(), focus.GetEndAtomIdx())
        ports = [[n.GetIdx() for n in mol.GetAtomWithIdx(x).GetNeighbors() if n.GetIdx() != y]
                 for x, y in (ends, ends[::-1])]
        refs = next((a, b) for a in ports[0] for b in ports[1] if a != b)
        focus.SetStereoAtoms(*refs)
        for same in (True, False):
            focus.SetStereo(Chem.BondStereo.STEREOCIS if same else Chem.BondStereo.STEREOTRANS)
            ref = isotope_reference(mol, 0)
            mark, = ref.substitutions
            assert {mark.atom} == set(ports[0]).intersection(ports[1])
            original = selected[name, same]
            for order, graph in enumerate((ref.derivative, reverse_axis(ref.derivative))):
                axis = graph.GetBondWithIdx(0)
                x, y = axis.GetBeginAtomIdx(), axis.GetEndAtomIdx()
                reading = read(graph, bond_index=0)
                rdkit = observed(graph, 0)
                assert reading.descriptor == original["reader"]
                if order == 0:
                    assert rdkit == original["RDKit"]
                stock_row(frames, name, graph, (x, y), rdkit)
                key = (name, x, same)
                assert key not in expected
                expected[key] = (reading, rdkit, mark.atom)

    census(visit)
    assert len(expected) == 36
    here = Path(__file__).resolve().parent
    folder.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=folder) as scratch:
        subprocess.run(["javac", "-cp", str(centres), "-d", scratch, str(here / "CentresProbe.java"),
                        str(here / "AsymmetricReturnTrace.java")], check=True)
        trace = subprocess.run(["java", "-Xmx256m", "-cp", os.pathsep.join((scratch, str(centres))),
                                "AsymmetricReturnTrace"], input=frames.getvalue(),
                               text=True, stdout=subprocess.PIPE, check=True, timeout=60)
    rows = list(csv.DictReader(StringIO(trace.stdout), delimiter="\t"))
    assert len(rows) == len(expected)
    flips = set()
    for row in rows:
        x, y, a, b, same = map(int, row["frame"].split(":"))
        key = row["skeleton"], x, bool(same)
        reading, rdkit, mark = expected.pop(key)
        assert int(row["mark"]) == mark
        assert row["fresh_letter"] == reading.descriptor
        assert [int(row[k]) for k in ("first_fresh", "second_fresh")] == [e.senior for e in reading.ends]
        assert [int(row[k]) for k in ("first_sphere", "second_sphere")] == [e.sphere for e in reading.ends]
        assert row["stock_letter"] == rdkit
        assert row["first_return"].startswith("real[") and row["second_return"].startswith("real[")
        assert row["inherited_return"] == "ring-duplicate[]"
        row["reader"] = reading.descriptor
        row["RDKit"] = rdkit
        row["RDKit_version"] = rdBase.rdkitVersion
        if x == 1 and rdkit != selected[row["skeleton"], bool(same)]["RDKit"]:
            flips.add(row["skeleton"])
    assert not expected
    invariant = {name for name, _ in selected} - flips
    assert invariant == {"CC1C2=C3C2C31"} and len(flips) == 8
    (folder / "input.tsv").write_text(frames.getvalue())
    with (folder / "trace.tsv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"Checked {len(rows)} literal frames. Reversing bond zero flips {len(flips)} of nine stock letters.")
    for name in sorted(flips):
        print(name)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("census_tsv", "centres", "folder"):
        parser.add_argument(arg, type=Path)
    run(**vars(parser.parse_args()))
