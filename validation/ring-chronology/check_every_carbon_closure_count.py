"""Check both priority directions for an all-carbon closure with exactly k old centres."""

import sys
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from unicyclic_constitutional_priority import ligand_keys

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def molecule(k: int, closed: bool) -> Chem.Mol:
    """Build a spine on vertices 0 through 2k+1, with ethyl and methyl ends."""
    if k < 1:
        raise ValueError("the number of old centres must be positive")
    n = 2 * k + 2
    m = Chem.RWMol()
    for _ in range(n):
        m.AddAtom(Chem.Atom(6))
    for i in range(n - 1):
        m.AddBond(i, i + 1, Chem.BondType.SINGLE)
    for site, length in [(0, 2), (n - 1, 1), *((2 * j, 1) for j in range(1, k + 1))]:
        parent = site
        for _ in range(length):
            atom = m.AddAtom(Chem.Atom(6))
            m.AddBond(parent, atom, Chem.BondType.SINGLE)
            parent = atom
    if closed:
        m.AddBond(0, n - 1, Chem.BondType.SINGLE)
    out = m.GetMol()
    Chem.SanitizeMol(out)
    return out


def labels(m: Chem.Mol, sites: list[int]) -> str:
    for atom in m.GetAtoms():
        atom.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    return "".join(m.GetAtomWithIdx(i).GetProp("_CIPCode") for i in sites)


def flip(word: str) -> str:
    return word.translate(str.maketrans("RS", "SR"))


def check(k: int) -> int:
    old, ring = molecule(k, False), molecule(k, True)
    sites = list(range(2, 2 * k + 1, 2))
    assert rdMolDescriptors.CalcMolFormula(old) == f"C{3 * k + 5}H{6 * k + 12}"
    assert rdMolDescriptors.CalcMolFormula(ring) == f"C{3 * k + 5}H{6 * k + 10}"
    assert [a.GetIdx() for a in old.GetAtoms() if a.GetTotalNumHs() == 1] == sites
    expected = []
    for j, i in enumerate(sites, start=1):
        a, b = i, 2 * (k + 1 - j)
        expected.append("R" if a >= b else "S")
        for m in (old, ring):
            atom = m.GetAtomWithIdx(i)
            assert [v.GetIdx() for v in atom.GetNeighbors()][:2] == [i - 1, i + 1]
            atom.SetChiralTag(CW)
        if k <= 10:
            keys = ligand_keys(ring, i)
            left, right = keys[i - 1], keys[i + 1]
            assert (left > right) == (a < b)
            assert left != right
            sphere = next(t for t, (x, y) in enumerate(zip(left, right), 1) if x != y)
            assert sphere == min(a + 2, b)
    assert labels(old, sites) == "".join(expected)
    assert labels(ring, sites) == flip("".join(expected))
    for j, i in enumerate(sites):
        for m in (ring, old):
            m.GetAtomWithIdx(i).SetChiralTag(CCW if expected[j] == "S" else CW)
    assert labels(old, sites) == "R" * k and labels(ring, sites) == "S" * k
    words = set()
    if k <= 9:
        for tags in product((CW, CCW), repeat=k):
            for i, tag in zip(sites, tags, strict=True):
                for m in (old, ring):
                    m.GetAtomWithIdx(i).SetChiralTag(tag)
            word = labels(old, sites)
            assert labels(ring, sites) == flip(word)
            words.add(word)
        assert len(words) == 2**k
    return len(words)


def main() -> None:
    counts = (*range(1, 33), 63, 64, 127)
    total = sum(check(k) for k in counts)
    assert total == 1022
    print(
        f"RDKit {rdBase.rdkitVersion}: {len(counts)} counts up to 127 old centres; "
        f"{total} indexed hand patterns at k=1 through 9; all complemented."
    )


if __name__ == "__main__":
    main()
