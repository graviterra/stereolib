"""Check fresh-end labels and tetrahedral parities on fixed-order molecular graphs."""

import argparse
import json
import sys
from itertools import combinations
from pathlib import Path
from random import Random

from check_polycyclic_alkene_priority import fixture
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from polycyclic_alkene_priority import (
    _blocks,
    _compare,
    _dag,
    _graph,
    read,
    read_tetrahedral,
)

DATA = ROOT / "docs/papers/polycyclic-alkene-recovery"
CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def audit(name, original, log, report=False):
    m = Chem.Mol(original)
    for obj in [*m.GetAtoms(), *m.GetBonds()]:
        if obj.HasProp("_CIPCode"):
            obj.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    h, z, adj, extra = _graph(m)
    blocks = _blocks(adj)
    groups = []
    n_atom = n_bond = seen_bond = 0
    for a in m.GetAtoms():
        if a.GetChiralTag() not in (CW, CCW):
            continue
        v = a.GetIdx()
        result = read_tetrahedral(m, v)
        assert result.priority is not None and result.descriptor == a.GetProp(
            "_CIPCode"
        )
        groups.append((v, adj[v]))
        n_atom += 1
    for b in m.GetBonds():
        ns = (b.GetBeginAtomIdx(), b.GetEndAtomIdx())
        if b.GetBondType() != Chem.BondType.DOUBLE or any(
            z[v] != 6 or len(adj[v]) != 3 for v in ns
        ):
            continue
        result = read(m, bond_index=b.GetIdx())
        expected = b.GetProp("_CIPCode") if b.HasProp("_CIPCode") else None
        assert result.descriptor == expected, (name, b.GetIdx(), expected, result)
        for end in result.ends:
            groups.append((end.atom, end.ligands))
        n_bond += bool(expected)
        seen_bond += 1
    if report:
        print(name, "R/S", n_atom, "E/Z", n_bond, "carbon double bonds", seen_bond)
    if log is not None and groups:
        queries = []
        for v, starts in groups:
            labels, marks, edges, tops, _, height = _dag(
                z, adj, blocks, extra, v, starts, 100000
            )
            for i, j in combinations(range(len(starts)), 2):
                rule, sign, _ = _compare(
                    labels, marks, edges, (tops[i], tops[j]), height
                )
                queries.append(
                    f"{v}:{starts[i]}:{starts[j]}:{sign if rule == '1a' else 0}:{sign}"
                )
        bs = ",".join(
            f"{b.GetBeginAtomIdx()}:{b.GetEndAtomIdx()}:{int(b.GetBondTypeAsDouble())}"
            for b in h.GetBonds()
        )
        log.write(
            "\t".join((name, ",".join(map(str, z)), bs, ";".join(queries))) + "\n"
        )
    return n_atom, n_bond


def main(log):
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    rng = Random(1620)
    total = [0, 0]
    for row in json.loads((DATA / "pubchem.json").read_text()):
        m = Chem.MolFromSmiles(row["SMILES"])
        obs = audit(row["compound"], m, log, True)
        total = [a + b for a, b in zip(total, obs, strict=True)]
        order = list(range(m.GetNumAtoms()))
        rng.shuffle(order)
        assert (
            audit(row["compound"] + "-renumbered", Chem.RenumberAtoms(m, order), log)
            == obs
        )
    for smi in ("N#C[C@@H](O)C=C", "C/C=C/C(=O)[C@H](C)O", r"C/C=C\C=C\[C@@H](Cl)C#N"):
        audit(smi, Chem.MolFromSmiles(smi), log)
    # Convert each isotope-free F/Cl alkene fixture to a four-ligand alcohol
    # sharing its cage and three-ring substituent. Use both physical hands.
    rows = (DATA / "centres-fixtures.tsv").read_text().splitlines()
    for line in rows:
        name, m, _ = fixture(line)
        g = Chem.RWMol(m)
        for i in (3, 2):
            g.RemoveAtom(i)
        g.GetAtomWithIdx(1).SetAtomicNum(8)
        g.GetBondBetweenAtoms(0, 1).SetBondType(Chem.BondType.SINGLE)
        m = g.GetMol()
        Chem.SanitizeMol(m)
        for tag in (CW, CCW):
            m.GetAtomWithIdx(0).SetChiralTag(tag)
            obs = audit(name + str(tag), m, log)
            assert obs == (1, 0)
    # PubChem name lookup returned an unconfigured alpha-pinene record;
    # tag handling must preserve unspecified geometry.
    assert total == [29, 3]
    tie = Chem.MolFromSmiles("C[C@H](F)C")
    assert read_tetrahedral(tie, 1).priority is None
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "29 PubChem R/S and 3 E/Z in both numberings; 96 duplicate-origin alcohol hands.",
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--export-centres", type=Path)
    arg = p.parse_args()
    if arg.export_centres:
        with arg.export_centres.open("w") as f:
            main(f)
    else:
        main(None)
