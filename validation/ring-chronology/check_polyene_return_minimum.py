"""Test pendant carbon minimality on a 4k-carbon ring of p=q-CH2-CH2 repeats.

The exhaustive rooted-tree screen for k=2 admits neutral acyclic C/H
pendants with localized single, double or triple bonds, attached by a single
bond. Sibling order is immaterial. The optional --all-stock assigns every
candidate through the minimum size with RDKit, including those failing the prefix.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product

from rdkit import Chem, rdBase

from check_single_ring_label_orbit import configure, read


@cache
def rooted(size, capacity):
    """All carbon trees with size carbons; the root has capacity outgoing bond units."""
    if size == 1:
        return ((),)
    result = []
    for arity in range(1, min(size - 1, capacity) + 1):
        for sizes in combinations_with_replacement(range(1, size), arity):
            if sum(sizes) != size - 1:
                continue
            for orders in product((1, 2, 3), repeat=arity):
                if sum(orders) > capacity:
                    continue
                slots = tuple(zip(sizes, orders, strict=True))
                if slots != tuple(sorted(slots)):
                    continue
                for kids in product(*(rooted(n, 4 - bond) for n, bond in slots)):
                    if any(slots[i] == slots[i + 1] and kids[i] > kids[i + 1]
                           for i in range(arity - 1)):
                        continue
                    result.append(tuple(zip(orders, kids, strict=True)))
    return tuple(result)


def smiles(node):
    children = [("", "", "=", "#")[order] + smiles(kid) for order, kid in node]
    return "C" + "".join("(" + ch + ")" for ch in children[:-1]) + "".join(children[-1:])


def prefix(node, incoming, depth):
    """Canonical charge tree truncated at depth, including terminal multiple-bond copies."""
    if depth == 1:
        return 6, ()
    valence = incoming + sum(order for order, _ in node)
    kids = [(1, ())] * (4 - valence) + [(6, ())] * (incoming - 1)
    for order, child in node:
        kids.extend([(6, ())] * (order - 1))
        kids.append(prefix(child, order, depth - 1))
    return 6, tuple(sorted(kids))


def capped(caps):
    if len(caps) == 1:
        return caps[0]
    middle = len(caps) // 2
    return "CCC=C(" + capped(caps[:middle]) + ")" + capped(caps[middle:])


def record(k, fragment, mask):
    mol = Chem.RWMol()
    for _ in range(4 * k):
        mol.AddAtom(Chem.Atom(6))
    for i in range(4 * k):
        j = (i + 1) % (4 * k)
        if i % 4:
            mol.AddBond(i, j, Chem.BondType.SINGLE)
        else:
            a, b = (j, i) if mask[i // 4] else (i, j)
            mol.AddBond(a, b, Chem.BondType.DOUBLE)
    frag = Chem.MolFromSmiles(fragment)
    for i in range(0, 4 * k, 4):
        start = mol.GetNumAtoms()
        mol.InsertMol(frag)
        mol.AddBond(i, start, Chem.BondType.SINGLE)
    Chem.SanitizeMol(mol)
    return read(configure(mol, k, (0,) * k, mask), k)


def chain(*bonds):
    node = ()
    for bond in reversed(bonds):
        node = ((bond, node),)
    return node


def check_exhaustive(all_stock):
    # The ideal binary-prefix atom at sphere IV (=p) has two real outgoing arms.
    branch = ((1, chain(1, 1)), (1, chain(1, 1)))
    reference = ((1, ((1, ((2, branch),)),)),)
    first = prefix(reference, 1, 3)
    target = prefix(reference, 1, 7)
    counts = []
    matches = Counter()
    decisions = Counter()
    minimum_decisions = Counter()
    winner = []
    for size in range(1, 12):
        trees = rooted(size, 3)
        counts.append(len(trees))
        for tree in trees:
            same = prefix(tree, 1, 3) == first and prefix(tree, 1, 7) == target
            if same:
                matches[size] += 1
            if same or all_stock:
                frag = smiles(tree)
                result = record(2, frag, (0, 1))
                if size < 11:
                    assert result in ("EE", "ZZ"), (frag, result)
                    decisions[result] += 1
                else:
                    minimum_decisions[result] += 1
                    if result == "ZE":
                        winner.append(frag)
                    else:
                        assert result in ("EE", "ZZ")
    assert counts == [1, 3, 8, 26, 88, 312, 1153, 4354, 16842, 66196, 263959]
    # At size 11 the single new carbon attaches to a terminal q via a
    # single, double or triple bond. Only the double-bonded cap reverses.
    assert matches == {10: 1, 11: 3}
    if all_stock:
        assert sum(decisions.values()) == sum(counts[:-1]) == 88983
        assert sum(minimum_decisions.values()) == counts[-1]
    # A leading dummy atom preserves the pendant attachment during canonicalization.
    expected = Chem.MolToSmiles(Chem.MolFromSmiles("*" + capped(("CCC", "CCC=C"))))
    assert len(winner) == 1 and Chem.MolToSmiles(Chem.MolFromSmiles("*" + winner[0])) == expected
    print(f"k=2, exhaustive counts by pendant size 1..11: {counts}; "
          f"prefix survivors {dict(matches)}; unique 11-C winner {winner[0]}; "
          f"subminimum stock readings {dict(decisions)}; size-11 stock readings {dict(minimum_decisions)}")
    return matches


def check_boundaries():
    # Distinct last-sphere nuclear rows: HHH, CHH, CCH (double or two
    # forward singles), CCC (triple). Both kinds of CCH are tried.
    caps = ("CCC", "CCCC", "CCC=C", "CCC(C)C", "CCC#C")
    for k in (2, 3, 4, 5):
        n = 2 ** (k - 1)
        mask = tuple(i % 2 for i in range(k))
        if k <= 3:
            cases = product(caps, repeat=n)
        else:
            cases = [tuple(caps[0] if i in bad else caps[2] for i in range(n))
                     for bad in ((), (0,), (0, 1), (0, n // 2), tuple(range(n)))]
            cases.append(tuple(caps[4] if i == n - 1 else caps[0] for i in range(n)))
        number = 0
        for leaves in cases:
            fragment = capped(leaves)
            actual = record(k, fragment, mask)
            deficient = sum(cap in caps[:2] for cap in leaves)
            if caps[4] in leaves:
                expected = "E" * k
            elif deficient >= 2:
                expected = "Z" * k
            else:
                expected = "".join("E" if x else "Z" for x in mask)
            assert actual == expected, (leaves, actual, expected)
            number += 1
        print(f"k={k}: {number} cap profiles replayed; "
              f"minimum {4 * 2**k - 5} carbons per pendant, {k * (4 * 2**k - 1)} total.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-stock", action="store_true", help="replay all 352,942 k=2 pendants of sizes 1 through 11")
    args = parser.parse_args()
    print(f"RDKit {rdBase.rdkitVersion}")
    check_exhaustive(args.all_stock)
    check_boundaries()
