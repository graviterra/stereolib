"""Verify that a uniform nine-site branched hydrocarbon has an injective molecular inverse."""

import sys
from collections import Counter, defaultdict
from itertools import combinations, pairwise, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from heterocycle_ring_recovery import assignments


def orbit(word, *, hands):
    reflected = word[::-1].translate(str.maketrans("01", "10")) if hands else word[::-1]
    return {w[i:] + w[:i] for w in (word, reflected) for i in range(len(word))}


def comparator(word, masks):
    # At positive donors 1,2 the outward carbon outranks the branch, while at
    # donors 3,4 the branch outranks the outward carbon. Negative arm swaps
    # the two cyclic slots. The focus order is two carbons, then T7, then H.
    h = tuple(bit == "1" for bit in word)
    n = len(h)
    labels = []
    for i, hand in enumerate(h):
        correction = masks[i % len(masks)]
        first_p = h[(i + 1) % n] ^ correction[0]
        first_m = h[i - 1] ^ correction[0] ^ True
        for d in range(2, n // 2 + 1):
            p = (h[(i + d) % n] ^ correction[d - 1]) == first_p
            m = (h[(i - d) % n] ^ correction[d - 1] ^ True) == first_m
            if p != m:
                labels.append("R" if hand == p else "S")
                break
        else:
            labels.append(
                ("r" if hand == first_p else "s") if first_p != first_m else "-"
            )
    return "".join(labels)


def small_ring_bound():
    # With multiple active-fixing axes and fewer than eight active sites,
    # every active site is axial. Rotations by two active steps and reflections
    # about any active site are constitutional, including for unequal pendants.
    for n in range(3, 8):
        step = 1 if n % 2 else 2
        possible = list(product((False, True), repeat=n // 2))
        words = ["".join(bits) for bits in product("01", repeat=n)]

        def canonical(w, step):
            refl = (w[0] + w[:0:-1]).translate(str.maketrans("01", "10"))
            return min(v[j:] + v[:j] for v in (w, refl) for j in range(0, len(w), step))

        reps = {w: canonical(w, step) for w in words}
        for masks in product(possible, repeat=step):
            seen = {}
            for word in words:
                array = comparator(word, masks)
                assert seen.setdefault(array, reps[word]) == reps[word]


def eight_sites():
    words = ["".join(t) for t in product("01", repeat=8)]
    reps = {w: min(orbit(w, hands=True)) for w in words}
    for masks in product(product((False, True), repeat=4), repeat=2):
        seen = {}
        for w in words:
            array = comparator(w, masks)
            if seen.setdefault(array, reps[w]) != reps[w]:
                break
        else:
            raise AssertionError(("no collision for masks", masks))
    a, b = "00101101", "10000111"
    assert b not in orbit(a, hands=True)
    assert all((a[i] != b[i]) == (i % 2 == 0) for i in range(8))
    for w in (a, b):
        for i, d in zip(range(0, 8, 2), (4, 2, 4, 2), strict=True):
            # First donor-pair hand XOR change, independent of the auxiliaries'
            # common constitutional parity at each distance.
            def pair_xor(j, i=i, w=w):
                return w[(i + j) % 8] != w[(i - j) % 8]

            assert d == next(j for j in (2, 3, 4) if pair_xor(j) != pair_xor(1))


def rdkit_opened_path(*, placeholders):
    """Independent Rule 1a checks for the four positive-arm auxiliaries."""
    from rdkit import Chem
    from rdkit.Chem import rdCIPLabeler

    m = Chem.RWMol()

    def carbon():
        return m.AddAtom(Chem.Atom(6))

    def bond(i, j):
        m.AddBond(i, j, Chem.BondType.SINGLE)

    sites = [carbon() for _ in range(19)]
    for i, j in pairwise(sites):
        bond(i, j)
    if placeholders:
        for end in (0, 18):
            for _ in range(3):
                bond(end, m.AddAtom(Chem.Atom(0)))

    def branch(j, k):
        tip = carbon()
        bond(j, tip)
        if k > 1:
            branch(tip, k - 1)
            branch(tip, k - 1)
        return tip

    tips = {j: branch(j, 7) for j in range(1, 18)}
    positions = (10, 11, 12, 13)
    for j in positions:
        atom = m.GetAtomWithIdx(j)
        frame = [j - 1, j + 1, None, tips[j]]
        order = [frame.index(v.GetIdx()) for v in atom.GetNeighbors()] + [
            frame.index(None)
        ]
        odd = sum(a > b for a, b in combinations(order, 2)) % 2
        atom.SetChiralTag(
            Chem.ChiralType.CHI_TETRAHEDRAL_CW
            if odd
            else Chem.ChiralType.CHI_TETRAHEDRAL_CCW
        )
    mol = m.GetMol()
    Chem.SanitizeMol(mol)
    rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=positions)
    result = "".join(mol.GetAtomWithIdx(j).GetProp("_CIPCode") for j in positions)
    assert result == "RRSS"
    print(
        "RDKit RRSS with "
        + ("duplicate placeholders" if placeholders else "methyl caps")
    )


def main():
    small_ring_bound()
    eight_sites()
    tree = 1
    for _ in range(7):
        tree = (1, tree, tree)
    sites = [(1, tree)] * 9
    classes, descriptor_classes = set(), set()
    fibers = defaultdict(list)
    for bits in product("01", repeat=9):
        word = "".join(bits)
        expected = comparator(word, [(True, True, False, False)])
        # Direct forward assignment at every one of the 512 numberings.
        actual = assignments(sites, tuple(v == "1" for v in word))
        assert "".join(row.descriptor or "-" for row in actual) == expected
        classes.add(min(orbit(word, hands=True)))
        descriptor_classes.add(min(orbit(expected, hands=False)))
        fibers[expected].append(word)
    assert len(classes) == len(descriptor_classes) == 30
    assert len(fibers) == 457 and Counter(map(len, fibers.values())) == {1: 402, 2: 55}
    assert all(
        len({min(orbit(w, hands=True)) for w in group}) == 1
        for group in fibers.values()
    )
    print(
        "512 inputs; 457 indexed arrays (402 singletons, 55 doublets); "
        "30 molecular configurations and 30 descriptor orbits."
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rdkit",
        action="store_true",
        help="also check both opened-path molecular controls",
    )
    args = parser.parse_args()
    main()
    if args.rdkit:
        for placeholders in (True, False):
            rdkit_opened_path(placeholders=placeholders)
