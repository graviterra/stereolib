"""Check colored-ring inversion against exhaustive hands and molecular CIP labels."""

import sys
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))

import colored_ring_recovery as inverse
from check_branched_cycloalkane_stereo import build_graph, molecular_letters, tree_key
from halocycloalkane_priority import assignments as simple_assignments


def representative(pairs, hands):
    # Transport four individually named ligand slots through each cyclic listing.
    n = len(pairs)
    words = []
    for start, direction in product(range(n), (-1, 1)):
        word = ""
        for j in range(n):
            i = (start + direction * j) % n
            source = tuple(map(tree_key, pairs[i]))
            dest = tuple(map(tree_key, pairs[j]))
            if sorted(source) != sorted(dest):
                break
            if hands[i] is None:
                word += "."
                continue
            slots = ([1, 0] if direction < 0 else [0, 1]) + [
                2 + source.index(x) for x in dest
            ]
            swaps = sum(a > b for a, b in combinations(slots, 2))
            word += str((int(hands[i]) + swaps) % 2)
        else:
            words.append(word)
    return min(words)


def small():
    # The independent simple-ring engine takes (previous, next, X, H).
    totals = [0, 0]
    for n in range(3, 6):
        for z in product((1, 9, 17), repeat=n):
            if z != min(z[i:] + z[:i] for i in range(n)):
                continue
            pairs = [((1, v) if i % 2 else (v, 1)) for i, v in enumerate(z)]
            fibers = defaultdict(set)
            for h in product(*[(None,) if v == 1 else (False, True) for v in z]):
                target = tuple(row.descriptor for row in simple_assignments(z, h))
                local = [
                    None if b is None else b ^ bool(i % 2) for i, b in enumerate(h)
                ]
                fibers[target].add(representative(pairs, local))
            for target, expected in fibers.items():
                got = inverse.recover(pairs, target)
                assert set(got.configurations) == expected, (
                    pairs,
                    target,
                    expected,
                    got,
                )
                if all(z != z[i:] + z[:i] for i in range(1, n)):
                    assert len(expected) == 1 and got.candidates_checked <= 4
            totals[0] += 1
            totals[1] += len(fibers)
    return totals


def molecular():
    me, cf3 = (1, 1, 1), (9, 9, 9)
    equal = ((1, me, 1), (me, 1, 1))
    cases = [
        # Two antipodal donors, no off-axis geometry.
        ([(cf3, 1), equal, (17, me), equal], (0, 2)),
        # Two tied foci and two constitutionally fixed off-axis donors.
        ([(53, 17), (cf3, 1), equal, (me, 1), equal, (1, cf3)], (0, 3)),
        # A single donor with no reference, and a nonprimitive colored ring.
        ([(me, 1), equal, equal], (0,)),
        ([(me, 1), (1, me)] * 2, (0, 1, 2, 3)),
    ]
    for pairs, tied in cases:
        fibers = defaultdict(set)
        for h in product(
            *[
                (None,) if tree_key(a) == tree_key(b) else (False, True)
                for a, b in pairs
            ]
        ):
            mol = build_graph(pairs, h)
            labels = molecular_letters(
                mol, len(pairs), list(reversed(range(mol.GetNumAtoms())))
            )
            fibers[tuple(labels)].add(representative(pairs, h))
        for labels, expected in fibers.items():
            got = inverse.recover(pairs, labels)
            assert got.tied_sites == tied and set(got.configurations) == expected


def large():
    # 32 independent input bits. The unique iodine destroys all nontrivial
    # rotations. Only its site and its antipode can lie on the reflection axis.
    n = 32
    pairs = [(53, 1)] + [(17, 1)] * (n - 1)
    hands = tuple(i % 3 == 1 for i in range(n))
    labels = tuple(
        row.descriptor for row in simple_assignments([53] + [17] * (n - 1), hands)
    )
    with patch.object(inverse, "assignments", wraps=inverse.assignments) as calls:
        got = inverse.recover(pairs, labels)
        assert calls.call_count == 5 and got.candidates_checked == 4
    assert got.tied_sites == (0, n // 2) and got.configurations == (
        representative(pairs, hands),
    )
    bad = list(labels)
    bad[1] = None
    assert not inverse.recover(pairs, bad).configurations


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    counts = small()
    molecular()
    large()
    print(
        f"Verified {counts[0]} small necklaces and {counts[1]} observed fibers, "
        "four RDKit controls and a primitive 32-site ring."
    )
