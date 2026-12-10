"""Independently compare the cyclic-word result to full RDKit CIP on explicit molecular graphs."""

import random
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from halocycloalkane_priority import assignments

ALPHABET = (1, 6, 7, 8, 9, 16, 17, 35, 53)


def molecule(z, h):
    """Build topology, then transport the specified parity into RDKit's neighbour order."""
    n = len(z)
    m = Chem.RWMol()
    for _ in z:
        m.AddAtom(Chem.Atom(6))
    for i in range(n):
        m.AddBond(i, (i + 1) % n, Chem.BondType.SINGLE)
    for i, a in enumerate(z):
        if a == 1:
            continue
        x = m.AddAtom(Chem.Atom(a))
        m.AddBond(i, x, Chem.BondType.SINGLE)
        focus = m.GetAtomWithIdx(i)
        adj = [v.GetIdx() for v in focus.GetNeighbors()]
        frame = [adj.index(v) for v in ((i - 1) % n, (i + 1) % n, x)]
        even = not (sum(p > q for p, q in combinations(frame, 2)) % 2)
        focus.SetChiralTag(
            Chem.ChiralType.CHI_TETRAHEDRAL_CW
            if h[i] == even
            else Chem.ChiralType.CHI_TETRAHEDRAL_CCW
        )
    mol = m.GetMol()
    Chem.SanitizeMol(mol)
    assert all(
        mol.GetAtomWithIdx(i).GetTotalNumHs() == (2 if a == 1 else 1)
        for i, a in enumerate(z)
    )
    return mol


def letters(mol, ids):
    # RenumberAtoms copies properties. Require labels freshly assigned here.
    for atom in mol.GetAtoms():
        atom.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    return [
        a.GetProp("_CIPCode") if a.HasProp("_CIPCode") else None
        for a in (mol.GetAtomWithIdx(i) for i in ids)
    ]


def blue_book():
    """P-93.5.1.1.2(b), the seven independently drawn stereochemical controls.

    Each sign transcribes Cl above/below the ring in figure locants 1..6.
    The boolean records whether the numbered traversal is counterclockwise
    in the Haworth projection with its near edge drawn bold.
    """
    examples = [
        ("++--++", True, "RRSRSS"),
        ("++-+++", True, "RRrSSs"),
        ("-+-+++", False, "RrSRsS"),
        ("+-++-+", True, "RrSRrS"),
        ("+-+-+-", False, "rrrrrr"),
        ("++++++", False, "ssssss"),
        ("+---++", False, "RRsSSs"),
    ]
    for face, ccw, annotated in examples:
        h = [(x == "+") == ccw for x in face]
        assert "".join(a.descriptor for a in assignments([17] * 6, h)) == annotated
    # Numbering of the third image and the name printed below it differ.
    # Read figure sites in order 4,3,2,1,6,5 for the name's numbering.
    a = examples[2][2]
    assert "".join(a[i - 1] for i in (4, 3, 2, 1, 6, 5)) == "RSrRSs"
    print("Blue Book P-93.5.1.1.2(b): seven six-centre drawings reproduced.")


def run():
    counts = Counter()
    rules = Counter()
    rng = random.Random(31827)

    def check(z, h, group, permute=False):
        n = len(z)
        assignments_ = assignments(z, h)
        out = [s.descriptor for s in assignments_]
        m = molecule(z, h)
        assert out == letters(m, range(n)), (z, h, out, letters(m, range(n)))
        if permute:
            p = list(range(m.GetNumAtoms()))
            rng.shuffle(p)
            assert out == letters(
                Chem.RenumberAtoms(m, p), [p.index(i) for i in range(n)]
            )
            # Reversing the convention swaps the prev and next frame slots.
            hr = [None if v is None else not v for v in h[::-1]]
            assert [s.descriptor for s in assignments(z[::-1], hr)] == out[::-1]
        counts[group] += 1
        rules.update(s.rule for s in assignments_)
        return out

    for n in range(3, 6):
        for alphabet, group in [
            ((9, 17), "exhaustive F/Cl"),
            ((1, 6, 8), "exhaustive CH2/Me/OH"),
        ]:
            for z in product(alphabet, repeat=n):
                for h in product(*[(None,) if a == 1 else (False, True) for a in z]):
                    check(z, h, group)
    for n in (3, 4, 5, 6, 7, 8, 10, 13, 17, 24, 32):
        for t in range(100):
            z = [rng.choice(ALPHABET) for _ in range(n)]
            if t % 4 == 0:
                z = [rng.choice(ALPHABET)] * n
            elif t % 4 == 1:
                for i in range(1, (n - 1) // 2 + 1):
                    z[-i] = z[i]
            elif t % 4 == 2:
                z = [rng.choice((1, 6)) for _ in range(n)]
            h = [None if a == 1 else rng.choice((False, True)) for a in z]
            check(z, h, "seeded", permute=t % 10 == 0)
    inv = {"S": "R", "R": "S", "s": "r", "r": "s"}
    for n in range(3, 11):
        for h in product((False, True), repeat=n):
            a, b = [check([x] + [17] * (n - 1), h, "one replacement") for x in (9, 35)]
            fixed = {0, n // 2} if n % 2 == 0 else {0}
            for i in set(range(n)) - fixed:
                assert a[i] in ("R", "S") and inv[a[i]] == b[i]
            for i in fixed:
                eq = [
                    h[(i + d) % n] == h[(i - d) % n] for d in range(1, (n - 1) // 2 + 1)
                ]
                if all(eq):
                    assert a[i] in ("r", "s") and inv[a[i]] == b[i]
                elif any(eq):
                    assert a[i] in ("R", "S") and a[i] == b[i]
                elif n % 2 == 0:
                    assert a[i] in ("R", "S") and inv[a[i]] == b[i]
                else:
                    assert a[i] is b[i] is None
    for n in (11, 24, 33, 64):
        h = [True] * n
        a, b = [check([x] + [17] * (n - 1), h, "long all-cis") for x in (9, 35)]
        assert all(inv[x] == y for x, y in zip(a, b, strict=True))
    print(
        f"RDKit {rdBase.rdkitVersion}: {sum(counts.values())} structures, {sum(rules.values())} ring sites."
    )
    print(dict(counts))
    print("Cases by analytical deciding rule:", dict(rules))


if __name__ == "__main__":
    blue_book()
    run()
