"""Verify the mixed O4/O6 terminal construction independently by whole-graph CIP."""

from functools import cache
from itertools import product

from check_glucopyranose_tree_cip import network_descriptors, network_molecule
from rdkit.Chem import rdCIPLabeler


def measure(n, edges, flips=(), acetyl=()):
    m, ids = network_molecule(n, edges, flips, acetyl)
    for atom in m.GetAtoms():
        if atom.HasProp("_CIPCode"):
            atom.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    actual = [
        "".join(
            m.GetAtomWithIdx(ids[i, 6 - c]).GetProp("_CIPCode") for c in range(1, 6)
        )
        for i in range(n)
    ]
    assert actual == network_descriptors(n, edges, flips, acetyl)
    return actual


def extremal_build(b, m, mixed):
    # First construct a host chain. Each hub supplies high- and low-class
    # ports for the same m-residue linear fragment. The final chain port is free.
    hubs = []  # (is_acetamido, chain slot, occupied tip slots)
    if mixed:
        q, r = divmod(b, 4)
        hubs = [(False, 2, (3, 4, 6)), (False, 2, (3, 4, 6)), (True, 4, (3, 6))] * q
        if r < 3:
            hubs += [(False, 2, (4, 6))] * r
        else:
            hubs += [(True, 4, (3, 6)), (False, None, (2, 3, 4, 6))]
    else:
        hubs = [(False, 2, (4, 6))] * b
    nh = len(hubs)
    edges = [(i, i - 1, hubs[i - 1][1]) for i in range(1, nh)]
    roots = []
    n = nh
    for i, (_, _, slots) in enumerate(hubs):
        for slot in slots:
            roots.append(n)
            edges.append((n, i, slot))
            edges.extend((j, j - 1, 4) for j in range(n + 1, n + m))
            n += m
    words = measure(n, edges, acetyl=[i for i, h in enumerate(hubs) if h[0]])
    assert (
        [words[i][0] for i in roots].count("R")
        == [words[i][0] for i in roots].count("S")
        == b
    )
    assert n == 2 * m * b + ((3 * b + 2) // 4 if mixed else b)
    return n


def brute_max(n, m, mixed):
    # Independently enumerate possible (high,low) copy counts on contracted
    # rooted trees; each marked leaf costs m residues. Unmarked vertices cost 1.
    @cache
    def options(size, high):
        if not size:
            return {(0, 0)}
        out = {(1, 0) if high else (0, 1)} if size == m else set()
        types = [(True, True, True, False)]
        if mixed:
            types.append((False, True, False))
        for state in types:
            out.update(forest(size - 1, state))
        return out

    @cache
    def forest(size, slots):
        if not slots:
            return {(0, 0)} if not size else set()
        return {
            (a + c, b + d)
            for cost in range(size + 1)
            for (a, b), (c, d) in product(
                options(cost, slots[0]), forest(size - cost, slots[1:])
            )
        }

    return max(min(r, s) for r, s in options(n, True))


def main():
    for k in (1, 2, 3, 4, 8, 16, 32):
        chain = [(i, i - 1, 2) for i in range(1, k)]
        leaves = [(k + 2 * i + j, i, p) for i in range(k) for j, p in enumerate((4, 6))]
        actual = measure(3 * k, chain + leaves)
        assert actual[k::2] == ["RRSSR"] * k and actual[k + 1 :: 2] == ["SRSSR"] * k
    # Same three-residue fragment, all possible focal configurations, in
    # two context classes. Donor C1 alone reverses; its descendants do not.
    inside = [(2, 1, 2), (3, 1, 4)]
    for mask in range(32):
        flips = [(1, j + 1) for j in range(5) if mask >> j & 1]
        for parent_nac in (False, True):
            acetyl = [0] if parent_nac else []
            words = {
                s: measure(4, [(1, 0, s)] + inside, flips, acetyl)[1:]
                for s in (3, 4, 6)
            }
            assert words[4][0][0] != words[6][0][0]
            assert words[4][0][1:] == words[6][0][1:] and words[4][1:] == words[6][1:]
            assert words[3] == words[6 if parent_nac else 4]
    for mixed in (False, True):
        for m in (1, 2, 3):
            for b in range(1, 13):
                extremal_build(b, m, mixed)
            for n in range(1, 19):
                expected = (4 * n + 1) // (8 * m + 3) if mixed else n // (2 * m + 1)
                assert brute_max(n, m, mixed) == expected
    print(
        "Sharp context-free-template bounds match independent tree counts through 18 residues and molecular witnesses at m=1,2,3."
    )
    print(
        "Unavoidable template errors confirmed at k=1,2,3,4,8,16,32 hubs; the last structure has 96 sugars."
    )
    print(
        "All 32 focal epimers preserve the one-bit attachment rule, including N-acetyl parent controls."
    )


if __name__ == "__main__":
    main()
