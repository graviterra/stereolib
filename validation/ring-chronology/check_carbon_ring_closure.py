"""Replay the all-centre C/H closure, its decisive spheres and its C8 minimum."""

import sys
from itertools import product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from unicyclic_constitutional_priority import ligand_keys

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def skeleton(n, closed):
    """Indices 0..n-1 form the spine. i+n is the first side carbon of i."""
    if n < 4 or n % 2:
        raise ValueError("use an even ring size of at least four")
    m = Chem.RWMol()
    for _ in range(2 * n + 2):
        m.AddAtom(Chem.Atom(6))
    bonds = [(i, i + 1) for i in range(n - 1)] + [(i, n + i) for i in range(n)]
    bonds += [(n, 2 * n), (2 * n - 1, 2 * n + 1)]
    if closed:
        bonds.append((0, n - 1))
    for a, b in bonds:
        m.AddBond(a, b, Chem.BondType.SINGLE)
    m = m.GetMol()
    Chem.SanitizeMol(m)
    return m


def labels(m, sites):
    for a in m.GetAtoms():
        a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    return "".join(m.GetAtomWithIdx(i).GetProp("_CIPCode") for i in sites)


def set_hands(m, sites, bits):
    for i, bit in zip(sites, bits, strict=True):
        m.GetAtomWithIdx(i).SetChiralTag(CCW if bit else CW)


def complement(s):
    assert set(s) <= {"R", "S"}
    return s.translate(str.maketrans("RS", "SR"))


def check_pair(n, exhaustive):
    opened, ring = (skeleton(n, closed) for closed in (False, True))
    assert rdMolDescriptors.CalcMolFormula(opened) == f"C{2 * n + 2}H{4 * n + 6}"
    assert rdMolDescriptors.CalcMolFormula(ring) == f"C{2 * n + 2}H{4 * n + 4}"
    sites = range(1, n - 1)

    def neighbours(m, i):
        return [v.GetIdx() for v in m.GetAtomWithIdx(i).GetNeighbors()]

    for i in sites:
        assert neighbours(opened, i) == neighbours(ring, i)
    set_hands(opened, sites, [0] * len(sites))
    # Calibrate fixed local tags once so the complete open word reads R.
    base = tuple(c == "S" for c in labels(opened, sites))
    set_hands(opened, sites, base)
    set_hands(ring, sites, base)
    assert labels(opened, sites) == "R" * len(sites)
    assert labels(ring, sites) == "S" * len(sites)
    order = list(range(ring.GetNumAtoms()))
    Random(314159 + n).shuffle(order)
    indices = [order.index(i) for i in sites]
    assert labels(Chem.RenumberAtoms(ring, order), indices) == "S" * len(sites)
    assert labels(Chem.RenumberAtoms(opened, order), indices) == "R" * len(sites)
    # Both seam atoms become ordinary stereocentres. Changing either tag
    # cannot change any pre-existing label.
    for end_bits in product((0, 1), repeat=2):
        set_hands(ring, (0, n - 1), end_bits)
        assert set(labels(ring, (0, n - 1))) <= {"R", "S"}
        assert labels(ring, sites) == "S" * len(sites)
    if exhaustive:
        words = set()
        for bits in product((0, 1), repeat=len(sites)):
            set_hands(opened, sites, bits)
            set_hands(ring, sites, bits)
            old = labels(opened, sites)
            assert labels(ring, sites) == complement(old)
            words.add(old)
        assert len(words) == 2 ** len(sites)
        # Independent constitution-only reader returns the exact winning row.
        for i in sites:
            keys = ligand_keys(ring, i)
            near, far = (i - 1, i + 1) if i < n // 2 else (i + 1, i - 1)
            a, b = keys[near], keys[far]
            sphere = next(j for j, (x, y) in enumerate(zip(a, b), start=1) if x != y)
            assert sphere == min(i, n - 1 - i) + 2
            assert a > b > keys[n + i]
        return len(words)
    return 0


def check_minimum():
    # Exhaustive leaf addition generates every acyclic alkane skeleton.
    # Canonical SMILES deduplicate isomorphs. Probe a single marked site
    # at a time so other marked stereocentres cannot resolve a tie.
    current = {"C": Chem.MolFromSmiles("C")}
    for n, count in enumerate((1, 1, 1, 2, 3, 5, 9, 18), start=1):
        assert len(current) == count
        candidates = set()
        for smi, m in current.items():
            centers = []
            for a in m.GetAtoms():
                if a.GetDegree() < 3:
                    continue
                copy = Chem.Mol(m)
                i = a.GetIdx()
                copy.GetAtomWithIdx(i).SetChiralTag(CW)
                rdCIPLabeler.AssignCIPLabels(copy)
                if copy.GetAtomWithIdx(i).HasProp("_CIPCode"):
                    centers.append(i)
            if len(centers) >= 2:
                candidates.add(smi)
        assert candidates == ({"CCC(C)C(C)CC"} if n == 8 else set())
        if n == 8:
            break
        following = {}
        for m in current.values():
            for a in m.GetAtoms():
                if a.GetDegree() >= 4:
                    continue
                expanded = Chem.RWMol(m)
                k = expanded.AddAtom(Chem.Atom(6))
                expanded.AddBond(a.GetIdx(), k, Chem.BondType.SINGLE)
                child = expanded.GetMol()
                Chem.SanitizeMol(child)
                following[Chem.MolToSmiles(child)] = child
        current = following


def check_small_controls():
    # In each SMILES, indices follow input order. Connecting two original
    # terminal carbons leaves the ordered neighbours of both C8 sites intact.
    c8 = Chem.MolFromSmiles("CC[C@@H](C)[C@H](C)CC")
    c7 = Chem.MolFromSmiles("CC(C)[C@H](C)CC")

    def close(m, pair):
        edited = Chem.RWMol(m)
        edited.AddBond(*pair, Chem.BondType.SINGLE)
        result = edited.GetMol()
        Chem.SanitizeMol(result)
        return result

    assert labels(c7, [3]) == "R"
    assert labels(close(c7, (1, 4)), [3]) == "S"
    assert labels(c8, [2, 4]) == "RR"
    for pair, expected in [
        ((3, 5), "SS"),
        ((3, 7), "SR"),
        ((0, 5), "RS"),
        ((0, 7), "RR"),
    ]:
        assert labels(close(c8, pair), [2, 4]) == expected
    # The two mixed cases correspond by symmetry if we discard atom mapping.
    assert Chem.MolToSmiles(close(c8, (0, 5))) == Chem.MolToSmiles(close(c8, (3, 7)))


def main():
    check_minimum()
    check_small_controls()
    total = 0
    for n in (4, 6, 8, 10, 16, 32, 64, 128):
        total += check_pair(n, n <= 10)
        print(f"{n}-membered ring: {n - 2} R to {n - 2} S")
    assert total == 340
    print(f"RDKit {rdBase.rdkitVersion}: 340 exhaustive hand patterns; C8 sharp.")


if __name__ == "__main__":
    main()
