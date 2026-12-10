"""Replay geminal-ring descriptors on explicit molecular graphs using true RDKit CIP."""

import random
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from substituted_ring_priority import ALPHABET, assignments


def molecular_letters(pairs, hands, rng):
    n = len(pairs)
    m = Chem.RWMol()
    for _ in pairs:
        m.AddAtom(Chem.Atom(6))
    for i in range(n):
        m.AddBond(i, (i + 1) % n, Chem.BondType.SINGLE)
    for i, pair in enumerate(pairs):
        frame = [(i - 1) % n, (i + 1) % n]
        for z in sorted(pair, reverse=True):
            t = m.AddAtom(Chem.Atom(z))
            m.AddBond(i, t, Chem.BondType.SINGLE)
            frame.append(t)
        if hands[i] is not None:
            atom = m.GetAtomWithIdx(i)
            order = [frame.index(v.GetIdx()) for v in atom.GetNeighbors()]
            odd = sum(a > b for a, b in combinations(order, 2)) % 2
            atom.SetChiralTag(
                Chem.ChiralType.CHI_TETRAHEDRAL_CW
                if hands[i] != odd
                else Chem.ChiralType.CHI_TETRAHEDRAL_CCW
            )
    mol = m.GetMol()
    Chem.SanitizeMol(mol)
    perm = list(range(mol.GetNumAtoms()))
    rng.shuffle(perm)
    mol = Chem.RenumberAtoms(mol, perm)
    rdCIPLabeler.AssignCIPLabels(mol)
    atoms = [mol.GetAtomWithIdx(perm.index(i)) for i in range(n)]
    return [
        atom.GetProp("_CIPCode") if atom.HasProp("_CIPCode") else None for atom in atoms
    ]


def main():
    rng = random.Random(38424)
    counts = Counter()
    trials = 0

    def check(pairs, hands):
        nonlocal trials
        answer = assignments(pairs, hands)
        expected = molecular_letters(pairs, hands, rng)
        assert [r.descriptor for r in answer] == expected, (
            pairs,
            hands,
            answer,
            expected,
        )
        counts.update(r.rule for r in answer)
        trials += 1

    choices = [
        (pair, h)
        for pair in [(1, 1), (6, 6), (6, 9), (9, 17), (1, 6)]
        for h in ([None] if pair[0] == pair[1] else [True, False])
    ]
    for n in [3, 4]:
        for sites in product(choices, repeat=n):
            check(*zip(*sites))
    colors = list(combinations_with_replacement(sorted(ALPHABET), 2))
    for n in range(3, 15):
        for k in range(100):
            word = [rng.choice(colors) for _ in range(n)]
            if k % 2:
                for i in range(1, (n - 1) // 2 + 1):
                    word[-i] = word[i]
            check(
                word, [None if a == b else rng.choice([True, False]) for a, b in word]
            )
    print(rdBase.rdkitVersion, trials, sum(counts.values()), dict(counts))


if __name__ == "__main__":
    main()
