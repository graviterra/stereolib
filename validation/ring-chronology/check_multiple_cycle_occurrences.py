"""Check strict occurrence readings on named and synthetic polycyclic molecular graphs."""

import sys
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_halocycloalkane_priority import molecule
from unicyclic_constitutional_priority import _combine

BORNEOL = "C[C%s]12CC[C%sH](C1(C)C)C[C%sH]2O"
PENDANT = "Cl[C%sH]1[C%sH]([C%sH](F)C)CCC1"
SPIRO = "[C%s]12([C%sH](F)CC1)[C%sH](Cl)CC2"
CW, CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def odd_inversions(values):
    return bool(sum(a > b for a, b in combinations(values, 2)) % 2)


def read(mol, root, arm):
    """Finite complete single-bond path expansion with original physical neighbour IDs."""
    mol = Chem.AddHs(mol)
    atoms = list(mol.GetAtoms())
    zs = [a.GetAtomicNum() for a in atoms]
    adj = [[v.GetIdx() for v in a.GetNeighbors()] for a in atoms]
    hands = {
        a.GetIdx(): a.GetChiralTag() == CW
        for a in atoms
        if a.GetChiralTag() in (CW, CCW)
    }
    assert arm in adj[root] and all(
        b.GetBondType() == Chem.BondType.SINGLE for b in mol.GetBonds()
    )
    tree = Chem.RWMol()
    neighbors, numbers, physical = [], [], []
    real, duplicate = {}, set()

    def vertex(z, original=None):
        j = tree.AddAtom(Chem.Atom(z))
        numbers.append(z)
        neighbors.append([])
        physical.append(original)
        return j

    def bond(i, j):
        neighbors[i].append(j)
        neighbors[j].append(i)
        tree.AddBond(i, j, Chem.BondType.SINGLE)

    def expand(path, parent=None):
        v = path[-1]
        j = vertex(zs[v], v)
        if parent is not None:
            bond(parent, j)
        if v in path[:-1]:
            duplicate.add(path)
            # Only saturated carbons close rings in these examples.
            assert zs[v] == 6
            for _ in range(3):
                bond(j, vertex(0))
            return
        real[j] = path
        for u in adj[v]:
            if len(path) == 1 or u != path[-2]:
                expand((*path, u), j)

    expand((root,))

    def ligand_key(j, parent):
        return _combine(
            numbers[j], [ligand_key(k, j) for k in neighbors[j] if k != parent]
        )

    readings = {}
    for j, path in real.items():
        v = path[-1]
        if v not in hands:
            continue
        labels = [physical[k] for k in neighbors[j]]
        assert sorted(labels) == sorted(adj[v])
        frame_change = odd_inversions([adj[v].index(k) for k in labels])
        hand = hands[v] ^ frame_change
        tree.GetAtomWithIdx(j).SetChiralTag(CW if hand else CCW)
        keys = [ligand_key(k, j) for k in neighbors[j]]
        if len(set(keys)) < 4:
            continue
        order = sorted(range(4), key=lambda k: keys[k], reverse=True)
        flip = odd_inversions(order)
        letter = "R" if hand ^ flip else "S"
        assert ((letter == "R") ^ flip ^ frame_change) == hands[v]
        readings[j] = (path, letter, tuple(labels[k] for k in order))
    # Direct RDKit assignments on the explicitly opened acyclic control.
    opened = tree.GetMol()
    Chem.SanitizeMol(opened)
    rdCIPLabeler.AssignCIPLabels(opened)
    for j, (_, letter, _) in readings.items():
        assert opened.GetAtomWithIdx(j).GetProp("_CIPCode") == letter
    rdCIPLabeler.AssignCIPLabels(mol)
    primary = {i: mol.GetAtomWithIdx(i).GetProp("_CIPCode") for i in hands}
    arm_readings = {
        p: (l, o) for p, l, o in readings.values() if len(p) == 1 or p[1] == arm
    }
    if (root,) in arm_readings:
        assert arm_readings[(root,)][0] == primary[root]
    return arm_readings, primary, duplicate


def main():
    if not __debug__:
        raise SystemExit("Replay requires assertions enabled")
    # Blue Book P-92.2.1.3 example 2: each pendant cycle must stop at its own entry.
    primary, _, duplicates = read(Chem.MolFromSmiles("O[C@H](C1CCC1)C1CC1"), 1, 2)
    assert primary[(1,)][0] == "S" and primary[(1,)][1][:3] == (0, 2, 6)
    assert {(1, 2, 3, 4, 5, 2), (1, 6, 7, 8, 6)} <= duplicates
    # P-92.5.2.2 example 3, using locants 1..6 on the original ring.
    h = [bool(x) for x in (0, 1, 0, 1, 1, 0)]
    obs, primary, _ = read(molecule([17] * 6, h), 0, 5)
    assert "".join(primary[i] for i in range(6)) == "RRRRSS"
    assert obs[(0, 5)][0] == "R" and obs[(0, 5)][1][:3] == (11, 0, 4)
    decalin = set()
    for a, b in product(("@", "@@"), repeat=2):
        mol = Chem.MolFromSmiles(f"C1CC[C{a}H]2CCCC[C{b}H]2C1")
        direct, primary, _ = read(mol, 3, 8)
        perimeter, _, _ = read(mol, 3, 2)
        assert not direct and primary[3] == ("s" if a == b else "r")
        assert set(perimeter) == {(3, 2, 1, 0, 9, 8)}
        donor = perimeter[(3, 2, 1, 0, 9, 8)][0]
        assert donor == ("S" if b == "@" else "R")
        decalin.add((primary[3], donor))
    assert len(decalin) == 4
    for fmt, root, arm, nimages in (
        (BORNEOL, 9, 8, 8),
        (SPIRO, 0, 1, 4),
        (PENDANT, 1, 2, 8),
    ):
        fibers = defaultdict(list)
        paired_records = set()
        for signs in product(("@", "@@"), repeat=3):
            mol = Chem.MolFromSmiles(fmt % signs)
            obs, primary, _ = read(mol, root, arm)
            fibers[tuple((p, l) for p, (l, _) in sorted(obs.items()))].append(signs)
            if fmt == BORNEOL and signs == ("@", "@", "@"):
                assert primary == {1: "S", 4: "S", 9: "R"}
                assert {p: l for p, (l, _) in obs.items()} == {
                    (9,): "R",
                    (9, 8, 4): "S",
                    (9, 8, 4, 3, 2, 1): "R",
                    (9, 8, 4, 5, 1): "R",
                }
            if fmt == PENDANT and signs == ("@", "@", "@"):
                assert {p: l for p, (l, _) in obs.items()} == {
                    (1,): "R",
                    (1, 2): "S",
                    (1, 2, 3): "R",
                }
            if fmt == SPIRO:
                other, _, _ = read(mol, root, 5)
                paired_records.add((obs[(0,)][0], obs[(0, 1)][0], other[(0, 5)][0]))
            if fmt == SPIRO and signs[:2] == ("@", "@"):
                assert {p: l for p, (l, _) in obs.items()} == {(0,): "S", (0, 1): "R"}
                assert primary[5] == ("R" if signs[2] == "@" else "S")
        if fmt == SPIRO:
            assert len(paired_records) == 8
        assert len(fibers) == nimages and all(
            len(group) == 8 // nimages for group in fibers.values()
        )
    print(
        f"RDKit {rdBase.rdkitVersion}: both Blue Book controls, four decalin words, 8 bornane hand words "
        "and 8 each on the substituted spiro and stereogenic-pendant rings passed."
    )


if __name__ == "__main__":
    main()
