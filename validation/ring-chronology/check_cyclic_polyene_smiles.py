"""Exhaust carrier marks independently and read every realizable eight-membered ring string."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from cyclic_polyene_smiles import encode


def minimum_by_search(atoms):
    n = len(atoms)//2
    costs = {}
    # signs[i] is the single bond entering double bond i, in traversal order.
    for signs in product((0, 1, None), repeat=n):
        if any(s is None and (atoms[2*i-1] != "C" or atoms[2*i] != "C")
               for i, s in enumerate(signs)):
            continue
        cost = 2 * signs.count(None)
        choices = []
        for i, a in enumerate(signs):
            b = signs[(i+1) % n]
            choices.append("ct" if a is None or b is None else "c" if a != b else "t")
        for word in product(*choices):
            frames = "".join(word)
            costs[frames] = min(costs.get(frames, cost), cost)
    return costs


def read_kekule(text):
    p = Chem.SmilesParserParams()
    p.sanitize = False
    p.removeHs = False
    m = Chem.MolFromSmiles(text, p)
    assert m is not None and m.GetNumConformers() == 0
    # Preserve the chosen Kekulé forms, including when a toolkit would aromatize.
    m.UpdatePropertyCache(strict=True)
    Chem.SetBondStereoFromDirections(m)
    atoms = [a for a in m.GetAtoms() if a.GetAtomicNum() != 1]
    ids = [a.GetIdx() for a in atoms]
    assert m.GetNumBonds() == m.GetNumAtoms() and m.GetBondBetweenAtoms(ids[-1], ids[0])
    frames = []
    for i in range(0, len(ids), 2):
        bond = m.GetBondBetweenAtoms(ids[i], ids[i+1])
        assert bond.GetBondType() == Chem.BondType.DOUBLE and bond.GetBeginAtomIdx() == ids[i]
        assert bond.GetStereo() in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS)
        a, b = bond.GetStereoAtoms()
        cis = (bond.GetStereo() == Chem.BondStereo.STEREOCIS) ^ (a != ids[i-1]) ^ (b != ids[(i+2) % len(ids)])
        frames.append("c" if cis else "t")
    return "".join(a.GetSymbol() for a in atoms), "".join(frames), m.GetNumAtoms()-len(ids)


def check(atoms, summary):
    costs = minimum_by_search(atoms)
    n = len(atoms)//2
    for word in product("ct", repeat=n):
        frames = "".join(word)
        try:
            text, start = encode(atoms, frames)
        except ValueError:
            assert frames not in costs
            summary["impossible"] += 1
            continue
        symbols, read, h = read_kekule(text)
        assert symbols == atoms[2*start:] + atoms[:2*start]
        assert read == frames[start:] + frames[:start]
        assert h == costs[frames]
        summary[h] += 1


if __name__ == "__main__":
    counts = Counter()
    for atoms in product("CN", repeat=8):
        check("".join(atoms), counts)
    assert counts == {0: 2048, 2: 1400, "impossible": 648}
    print("4,096 indexed eight-membered cases:", counts)
    more = Counter()
    for n in (3, 5, 6, 7):
        for atoms in ("CC"*n, "CN"*n):
            check(atoms, more)
    print("Other ring sizes:", more)
