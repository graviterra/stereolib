"""Replay primary and occurrence-specific alkene assignments, with optional TSV export."""

import argparse
import json
import sys
from dataclasses import replace
from itertools import product
from pathlib import Path

from check_alkene_auxiliaries import CASES, FRAMES, pairing
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_occurrence_priority import reporters
from polycyclic_alkene_priority import (
    StateLimitError,
    _blocks,
    _Focus,
    _graph,
    _isotope_offsets,
    read,
    read_tetrahedral,
)

ST = Chem.BondStereo
CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
DOUBLE = Chem.BondType.DOUBLE
SINGLE = Chem.BondType.SINGLE


def ring(n, bits, tetra=False):
    """n methylenes on each path between the two ring foci."""
    size = 2 * n + 2
    mol = Chem.RWMol()
    for _ in range(size):
        mol.AddAtom(Chem.Atom(6))
    for i in range(size):
        mol.AddBond(i, (i + 1) % size, SINGLE)
    for i, v in enumerate((0, n + 1)):
        if i == 0 and tetra:
            for z in (9, 17):
                mol.AddBond(v, mol.AddAtom(Chem.Atom(z)), SINGLE)
            mol.GetAtomWithIdx(v).SetChiralTag(CW if bits[0] else CCW)
            continue
        end, methyl = [mol.AddAtom(Chem.Atom(6)) for _ in range(2)]
        mol.AddBond(v, end, DOUBLE)
        mol.AddBond(end, methyl, SINGLE)
        bond = mol.GetBondBetweenAtoms(v, end)
        bond.SetStereoAtoms((v + 1) % size, methyl)
        bond.SetStereo(ST.STEREOCIS if bits[i] else ST.STEREOTRANS)
    Chem.SanitizeMol(mol)
    return mol.GetMol()


def fresh_rdkit(mol):
    fresh = Chem.Mol(mol)
    for site in (*fresh.GetAtoms(), *fresh.GetBonds()):
        if site.HasProp("_CIPCode"):
            site.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(fresh)
    return fresh


def export(stream, name, mol, labels, tetra=None):
    if stream is None:
        return
    full = Chem.AddHs(mol)
    atoms = ",".join(f"{a.GetAtomicNum()}:{a.GetIsotope()}" for a in full.GetAtoms())
    bonds = ",".join(
        f"{b.GetBeginAtomIdx()}:{b.GetEndAtomIdx()}:{int(b.GetBondTypeAsDouble())}"
        for b in full.GetBonds()
    )
    frames = []
    for b in full.GetBonds():
        if b.GetBondType() == DOUBLE:
            u, v = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
            a, c = b.GetStereoAtoms()
            cis = int(b.GetStereo() in (ST.STEREOCIS, ST.STEREOZ))
            frames.append(f"{u}:{v}:{a}:{c}:{cis}")
    tet = ""
    if tetra is not None:
        atom, label = tetra
        focus = full.GetAtomWithIdx(atom)
        ns = [n.GetIdx() for n in focus.GetNeighbors()]
        tet = ":".join(map(str, (atom, *ns, int(focus.GetChiralTag() == CW), label)))
    stream.write(
        "\t".join((name, atoms, bonds, ";".join(frames), ",".join(labels), tet)) + "\n"
    )


def cyclic(n, bits, stream):
    mol = ring(n, bits)
    oracle = fresh_rdkit(mol)
    result = []
    for i, bond in enumerate(b for b in mol.GetBonds() if b.GetBondType() == DOUBLE):
        index = bond.GetIdx()
        reading = read(mol, bond_index=index)
        expected = "E" if bits[0] == bits[1] else "Z"
        assert (
            reading.descriptor
            == expected
            == oracle.GetBondWithIdx(index).GetProp("_CIPCode")
        )
        result.append(reading.descriptor)
        head = reading.ends[0]
        direction = -1 if bits[1 - i] else 1
        assert head.senior == (head.atom + direction) % (2 * n + 2)
        # The retained observer attaches the auxiliary to the nearer alkene
        # carbon. Attaching it to the far carbon would give sphere n+2.
        assert (head.rule, head.sphere) == ("Centres-3", n + 1)
        assert head.retained_occurrences == 12 * n + 27 > head.states
        if bits == (False, False):
            assert read(mol, head.retained_occurrences, bond_index=index) == reading
            try:
                read(mol, head.retained_occurrences - 1, bond_index=index)
            except StateLimitError as exc:
                assert "Retained" in str(exc)
            else:
                raise AssertionError("Partial retained tree produced a result")
        # Both ring arms reach exactly the same physical remote double bond.
        # Reflection across the two ring foci preserves every physical primary
        # bond label. Such labels therefore cannot separate the arms.
        h, z, adj, extra = _graph(mol)
        sites = reporters(h, z, adj, index)
        copies = {
            axis: replace(site, fixed=1 + (expected == "Z"))
            for axis, site in sites.items()
        }
        collapsed = _Focus(
            z,
            adj,
            _blocks(adj),
            extra,
            head.atom,
            head.ligands,
            10000,
            _isotope_offsets(h),
            copies,
        )
        assert collapsed.compare(0, 1) == (None, 0, None)
    export(stream, f"cycle{2 * n + 2}-{int(bits[0])}{int(bits[1])}", mol, result)


def alcohol(stream):
    for tag, expected in (("@", "R"), ("@@", "S")):
        # Blue Book P-92.4.2.1, example 1, and its reflected C7 frame.
        mol = Chem.MolFromSmiles(r"C/C=C\CCC[C" + tag + "H](O)CCC/C=C/C")
        oracle = fresh_rdkit(mol)
        tetra = read_tetrahedral(mol, 6)
        assert (
            tetra.descriptor == expected == oracle.GetAtomWithIdx(6).GetProp("_CIPCode")
        )
        assert tetra.priority[:3] == (7, 5, 8)
        result = []
        for b in mol.GetBonds():
            if b.GetBondType() == DOUBLE:
                desc = read(mol, bond_index=b.GetIdx()).descriptor
                assert desc == oracle.GetBondWithIdx(b.GetIdx()).GetProp("_CIPCode")
                result.append(desc)
        assert result == ["Z", "E"]
        export(stream, f"tridecadienol-{expected}", mol, result, (6, tetra.descriptor))


def cyclic_tetra(n, bits):
    mol = ring(n, bits, tetra=True)
    oracle = fresh_rdkit(mol)
    # The root has two distinct halogens but the ring arms have identical
    # constitutions. Opposite paths see opposite readings of one ethylidene.
    result = read_tetrahedral(mol, 0)
    assert result.descriptor in ("R", "S")
    assert result.descriptor == oracle.GetAtomWithIdx(0).GetProp("_CIPCode")
    assert result.retained_occurrences > result.states
    return result.descriptor


def nested_entered_frames(stream):
    # Archived geometries, fixed four-ray projections and expected ring result
    # from the NestedAlkeneAuxiliary Lean and independent Jmol replay.
    data = json.loads(CASES.with_name("nested.json").read_text())
    expected_ring = {
        "halfturn-00": "Z",
        "halfturn-10": None,
        "halfturn-01": None,
        "halfturn-11": "E",
    }
    for row in data["samples"]:
        mol = Chem.RWMol()
        for i in range(len(row["points"])):
            mol.AddAtom(Chem.Atom(6 if i < data["carbons"] else 1))
        for u, v, order in data["bonds"]:
            mol.AddBond(u, v, DOUBLE if order == 2 else SINGLE)
        Chem.SanitizeMol(mol)
        for f in FRAMES["nested"]:
            u, v, a, _, c, _ = f
            b = mol.GetBondBetweenAtoms(u, v)
            b.SetStereoAtoms(a, c)
            b.SetStereo(ST.STEREOCIS if pairing(row["points"], *f) else ST.STEREOTRANS)
        results = [
            read(mol, bond_index=mol.GetBondBetweenAtoms(u, v).GetIdx())
            for u, v in data["axes"]
        ]
        codes = [r.descriptor for r in results]
        outer = expected_ring[row["name"]]
        assert codes == [outer, outer, *row["reader"][2:]]
        if outer:
            assert (results[0].ends[0].senior, results[0].ends[0].sphere) == (
                1 if outer == "Z" else 5,
                3,
            )
            export(stream, f"nested-{row['name']}", mol, codes)


def main(stream):
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    for n in (1, 2, 3, 8):
        for bits in product((False, True), repeat=2):
            cyclic(n, bits, stream)
        codes = [cyclic_tetra(n, bits) for bits in product((False, True), repeat=2)]
        assert codes[0] == codes[3] != codes[1] == codes[2]
    alcohol(stream)
    nested_entered_frames(stream)
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "32 cyclic E/Z, 16 cyclic R/S, two acyclic alcohol frames and 16 nested bond readings passed.",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    args = parser.parse_args()
    if args.export_centres:
        with args.export_centres.open("w") as stream:
            main(stream)
    else:
        main(None)
