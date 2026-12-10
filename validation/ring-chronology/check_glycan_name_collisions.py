"""Check four literal PubChem name collisions using 2D SDFs and GlyGen sequences."""

import json
import re
from pathlib import Path

from check_glycan_public_panel import compare
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/glycan-fragment-transfer"
SRC = DATA / "independent"
# Source SDF atom numbers start at 1. Paths start at the reducing residue.
CASES = [
    (91859405, 91858366, 66, "RS", (4, 4, 6, 3), "ab"),
    (91848153, 91862872, 75, "RS", (4, 4, 3, 6), "ba"),
    (91854055, 91858938, 58, "SR", (4, 4, 3), "ba"),
    (101591430, 156619132, 66, "RS", (4, 4, 6, 3), "ab"),
]


def wurcs_residues(sequence):
    """Read only the seven-residue unambiguous WURCS trees in this witness packet."""
    header, order, bonds = sequence.rsplit("/", 2)
    types = re.findall(r"\[([^\]]+)\]", header)
    ids = order.split("-")
    assert len(ids) == 7
    parents = {}
    for word in bonds.split("_"):
        m = re.fullmatch(r"([a-g])([346])-([b-g])1", word)
        parent, slot, child = m.groups()
        assert child not in parents
        parents[child] = parent, int(slot)

    def path(label):
        if label == "a":
            return ()
        parent, slot = parents[label]
        assert parent < label
        return (*path(parent), slot)

    result = {path(chr(97 + i)): types[int(t) - 1] for i, t in enumerate(ids)}
    assert len(result) == 7
    return result


def sdf_sites(m):
    """Walk each deposited sugar ring and compare C1 and C5 substituent faces."""

    def neighbours(v):
        return [n.GetIdx() for n in m.GetAtomWithIdx(v).GetNeighbors()]

    def element(v):
        return m.GetAtomWithIdx(v).GetAtomicNum()

    def local(v, desired):
        atom = m.GetAtomWithIdx(v)
        ns = neighbours(v)
        assert atom.GetTotalNumHs() == 1 and set(ns) == set(desired)
        p = [ns.index(k) for k in desired]
        assert atom.GetChiralTag() in (
            Chem.ChiralType.CHI_TETRAHEDRAL_CW,
            Chem.ChiralType.CHI_TETRAHEDRAL_CCW,
        )
        return (atom.GetChiralTag() == Chem.ChiralType.CHI_TETRAHEDRAL_CW) ^ bool(
            sum(x > y for i, x in enumerate(p) for y in p[i + 1 :]) % 2
        )

    sites, locants = {}, {}
    for r in m.GetRingInfo().AtomRings():
        assert len(r) == 6
        (o,) = [v for v in r if element(v) == 8]
        (c1,) = [
            v for v in neighbours(o) if sum(element(n) == 8 for n in neighbours(v)) == 2
        ]
        oriented = [o, c1]
        while len(oriented) < 6:
            (v,) = (set(neighbours(oriented[-1])) & set(r)) - set(oriented)
            oriented.append(v)
        _, _, c2, c3, c4, c5 = oriented
        (c6,) = set(neighbours(c5)) - set(r)
        (bridge,) = set(neighbours(c1)) - set(r)
        assert element(c6) == 6 and element(bridge) == 8
        face = "b" if local(c1, [o, c2, bridge]) == local(c5, [c4, o, c6]) else "a"
        (parent_atom,) = (set(neighbours(bridge)) - {c1}) or {None}
        sites[c1] = parent_atom, face
        locants.update({v: (c1, k) for k, v in enumerate([c2, c3, c4, c5, c6], 2)})

    def path(c1):
        parent_atom = sites[c1][0]
        if parent_atom is None:
            return ()
        parent, slot = locants[parent_atom]
        return (*path(parent), slot)

    return {c1: (path(c1), v[1]) for c1, v in sites.items()}


def read_sdf(cid, names, structures):
    (m,) = Chem.SDMolSupplier(str(SRC / f"{cid}.sdf"))
    assert m.GetProp("PUBCHEM_COMPOUND_CID") == str(cid)
    assert m.GetProp("PUBCHEM_IUPAC_NAME") == names[cid]
    assert Chem.MolToSmiles(m) == Chem.MolToSmiles(
        Chem.MolFromSmiles(structures[cid]["SMILES"])
    )
    assert Chem.MolToInchi(m) == m.GetProp("PUBCHEM_IUPAC_INCHI")
    assert (
        Chem.MolToInchiKey(m)
        == structures[cid]["InChIKey"]
        == m.GetProp("PUBCHEM_IUPAC_INCHIKEY")
    )
    return m


def main():
    names = {
        r["CID"]: r["IUPACName"] for r in json.loads((DATA / "names.json").read_text())
    }
    structs = {r["CID"]: r for r in json.loads((DATA / "structures.json").read_text())}
    seq = {r["CID"]: r for r in json.loads((SRC / "glygen.json").read_text())}
    for a, b, atom, cip, path, pair in CASES:
        left, right = [read_sdf(cid, names, structs) for cid in (a, b)]
        assert (
            left.GetProp("PUBCHEM_IUPAC_NAME").encode()
            == right.GetProp("PUBCHEM_IUPAC_NAME").encode()
        )
        assert Chem.MolToInchiKey(left) != Chem.MolToInchiKey(right)
        assert compare(left, Chem.MolToSmiles(right)) == (
            "stereo discrepancy",
            [(atom - 1, "opposite assigned configuration")],
        )
        (mapping,) = right.GetSubstructMatches(
            left, useChirality=False, uniquify=False, maxMatches=2
        )
        assert mapping[atom - 1] == atom - 1
        for i, (cid, mol) in enumerate(((a, left), (b, right))):
            rdCIPLabeler.AssignCIPLabels(mol)
            center = mol.GetAtomWithIdx(atom - 1)
            assert center.GetProp("_CIPCode") == cip[i]
            assert center.GetAtomicNum() == 6 and center.GetTotalNumHs() == 1
            assert sorted(n.GetAtomicNum() for n in center.GetNeighbors()) == [6, 8, 8]
            assert center.IsInRingSize(6)
            assert sdf_sites(mol)[atom - 1] == (path, pair[i])
            gly = seq[cid]
            assert gly["number_monosaccharides"] == 7
            assert "GlyTouCan:" + gly["glytoucan"]["glytoucan_ac"] in json.loads(
                (SRC / f"{cid}-names.json").read_text()
            )
        l, r = [wurcs_residues(seq[cid]["wurcs"]) for cid in (a, b)]
        assert set(l) == set(r) and [key for key in l if l[key] != r[key]] == [path]
        assert [m[path] for m in (l, r)] == [f"a1122h-1{x}_1-5" for x in pair]
        # Exactly one spelled-out donor anomer changes in GlyGen's independent IUPAC field.
        sl, sr = (seq[cid]["iupac"] for cid in (a, b))
        assert sl != sr and sl.replace("alpha-", "").replace("beta-", "") == sr.replace(
            "alpha-", ""
        ).replace("beta-", "")
        assert [
            (x, y)
            for x, y in zip(
                re.findall(r"alpha|beta", sl),
                re.findall(r"alpha|beta", sr),
                strict=True,
            )
            if x != y
        ] == [tuple("alpha" if x == "a" else "beta" for x in pair)]
        print(
            a, b, "exact name collision; SDF atom", atom, cip, "GlyGen path", path, pair
        )


if __name__ == "__main__":
    main()
