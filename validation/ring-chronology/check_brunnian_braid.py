"""Check Milnor computations independently on free words, braid moves and deletions."""

import sys
from itertools import combinations, permutations
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from brunnian_braid import (
    artin_identity,
    brunnian_family,
    certify,
    commutator,
    delete_strand,
    diagram_milnor,
    diagram_mu123,
    free_reduce,
    inverse,
    milnor_mu,
    power,
)


def explicit_longitudes(n, word):
    """Independent unreduced-alphabet route: follow full meridian and longitude words."""
    slots = [(i, (i,), ()) for i in range(1, n + 1)]
    for g in word:
        i = abs(g) - 1
        left, right = slots[i : i + 2]
        over, (tag, meridian, longitude) = (left, right) if g > 0 else (right, left)
        letter = over[1] if g > 0 else inverse(over[1])
        image = free_reduce((*inverse(letter), *meridian, *letter))
        under = tag, image, free_reduce((*longitude, *letter))
        slots[i : i + 2] = (under, over) if g > 0 else (over, under)
    out = []
    for i, (tag, mu, longitude) in enumerate(slots, 1):
        assert tag == i and mu == free_reduce((*inverse(longitude), i, *longitude))
        out.append(longitude)
    return out


def coefficient(word, sequence):
    """Word-by-word Magnus product; a single occurrence of any sought index is possible."""
    partial = [1] + [0] * len(sequence)
    for g in word:
        if abs(g) in sequence:
            i = sequence.index(abs(g))
            partial[i + 1] += (1 if g > 0 else -1) * partial[i]
    return partial[-1]


def direct_gauss_coefficient(words, sequence):
    """Independent free-word calculation for a classical diagram, without matrix arithmetic.

    Intermediate words can grow rapidly; used only for the small degrees in
    our controls. This calculation alone checks no indeterminacy.
    """
    arcs = {k: (i,) for i, row in enumerate(words, 1) for k, over, _ in row if over}
    for _ in sequence[:-1]:
        next_arcs = {}
        for i, row in enumerate(words, 1):
            longitude = ()
            for k, over, s in row:
                if over:
                    next_arcs[k] = free_reduce((*inverse(longitude), i, *longitude))
                else:
                    meridian = arcs[k]
                    longitude = free_reduce((*longitude, *(meridian if s == 1 else inverse(meridian))))
            if i == sequence[-1]:
                target = longitude
        arcs = next_arcs
    return coefficient(target, sequence[:-1])


def check_ranks_and_relations():
    rng = Random(1954)
    for n in (2, 3, 4):
        allowed = [s * j for j in range(1, n) for s in (-1, 1)]
        for _ in range(12):
            # Conjugate a pure full twist to keep exact free words short.
            a = tuple(rng.choice(allowed) for _ in range(4))
            b = (rng.choice(allowed),) * 2
            w = (*a, *b, *inverse(a))
            l = explicit_longitudes(n, w)
            for k in range(2, n + 1):
                for ids in permutations(range(1, n + 1), k):
                    assert milnor_mu(n, w, ids) == coefficient(l[ids[-1] - 1], ids[:-1])
    assert artin_identity(3, (*[1, 2, 1], *inverse((2, 1, 2))))
    assert artin_identity(4, commutator((1,), (3,)))
    assert not artin_identity(3, (1, 1))
    assert not artin_identity(3, (1, -2) * 3)
    # An Artin relation in a deletion cannot be resolved solely by free cancellation.
    uncancelled = (*[1, 2, 1], *inverse((2, 1, 2)))
    assert uncancelled and artin_identity(3, uncancelled)
    assert certify(4, uncancelled).unoriented_divisor == 0


def check_borromean():
    braid = (1, -2) * 3
    for k in (-9, -3, -2, -1, 0, 1, 2, 3, 9):
        w = power(braid, k)
        cert = certify(3, w)
        assert cert.ordered_mu == -k and cert.unoriented_divisor == abs(k)
        assert cert.deletion_words == ((), (), ())
        for a, b in permutations((1, 2, 3), 2):
            assert milnor_mu(3, w, (a, b)) == 0
        for p in permutations((1, 2, 3)):
            inversions = sum(a > b for a, b in combinations(p, 2))
            assert milnor_mu(3, w, p) == (-1) ** inversions * (-k)
        # Conjugation by a nonpure braid exchanges component names in the closure.
        for c in ((1,), (2, 1), (-2,)):
            wc = (*c, *w, *inverse(c))
            assert certify(3, wc).unoriented_divisor == abs(k)
    # Commutator convention and ordinary linking number both have known anchors.
    assert milnor_mu(2, (1, 1), (1, 2)) == 1
    assert milnor_mu(2, (-1, -1), (2, 1)) == -1


def check_higher():
    for n in range(2, 9):
        w = brunnian_family(n)
        ids = tuple(range(1, n + 1))
        assert certify(n, w).ordered_mu == certify(n, w).unoriented_divisor == 1
        for k in (-2, 2, 3):
            v = power(w, k)
            assert milnor_mu(n, v, ids) == k
            assert all(not delete_strand(n, v, i) for i in ids)
            if n <= 5:
                c = certify(n, v)
                assert c.ordered_mu == k and c.unoriented_divisor == abs(k)
        # Every proper subset of the terminal index sequence has zero mu.
        for length in range(2, n):
            for sub in combinations(ids, length):
                assert milnor_mu(n, w, sub) == 0
        if n <= 5:
            # Check full top-degree tensor, cyclic symmetry and integer additivity.
            for p in permutations(ids):
                a = milnor_mu(n, w, p)
                assert a == milnor_mu(n, w, p[1:] + p[:1])
                assert 2 * a == milnor_mu(n, power(w, 2), p)


def closed_rows(n, word):
    """Follow numbered strands into Gauss words, without any meridian transport."""
    paths, slots = [[] for _ in range(n)], list(range(n))
    for k, g in enumerate(word):
        i = abs(g) - 1
        a, b = slots[i : i + 2]
        slots[i : i + 2] = (b, a)
        s = 1 if g > 0 else -1
        paths[a].append((k, g > 0, s))
        paths[b].append((k, g < 0, s))
    assert slots == list(range(n))
    return tuple(map(tuple, paths))


def check_closed_diagrams():
    rng = Random(1957)
    for n in range(2, 7):
        w = brunnian_family(n)
        ids = tuple(range(1, n + 1))
        words = closed_rows(n, w)
        assert diagram_milnor(words, ids) == 1
        # Changing all starting points and using the other end of a chemical chain.
        shifted = []
        for r in words:
            t = rng.randrange(len(r))
            shifted.append(r[t:] + r[:t])
        # All orientations reverse, so mixed crossing signs are unchanged.
        flipped = [tuple(reversed(r)) for r in reversed(shifted)]
        assert diagram_milnor(flipped, ids) == 1
        mirrored = [tuple((i, o, -s) for i, o, s in row) for row in words]
        assert diagram_milnor(mirrored, ids) == (-1) ** (n - 1)
        assert milnor_mu(n, tuple(-g for g in w), ids) == (-1) ** (n - 1)
    # An independently found short four-braid with nonempty deletion words.
    four = (1, 2, -3, 2, -1, 2, -3, -3, -2, 1, -2, 3, -2, 1)
    cert = certify(4, four)
    assert any(cert.deletion_words) and cert.ordered_mu == -1 and cert.unoriented_divisor == 1
    assert diagram_milnor(closed_rows(4, four), (1, 2, 3, 4)) == -1
    for k in (-4, -1, 0, 1, 6):
        w = power((1, -2) * 3, k)
        rows = closed_rows(3, w)
        assert diagram_milnor(rows, (1, 2, 3)) == diagram_mu123(rows) == -k


def check_refusals():
    for callback in (
        lambda: certify(3, (1,)),
        lambda: certify(3, (1, 1)),
        lambda: certify(1, ()),
        lambda: certify(3, (3,)),
        lambda: artin_identity(3, (4, -4)),
        lambda: milnor_mu(3, (), (1, 1, 3)),
        lambda: milnor_mu(3, (), (0, 1)),
        lambda: delete_strand(3, (), 4),
        lambda: artin_identity(3, (1, -2) * 3, max_letters=3),
        lambda: diagram_milnor(closed_rows(3, (1, 1)), (1, 2, 3)),
        lambda: diagram_mu123(closed_rows(3, (1, 1))),
        lambda: diagram_milnor((((0, True, 1),), ()), (1, 2)),
    ):
        try:
            callback()
        except ValueError:
            continue
        raise AssertionError("invalid certificate accepted")


if __name__ == "__main__":
    check_ranks_and_relations()
    check_borromean()
    check_higher()
    check_closed_diagrams()
    check_refusals()
    print("Free-word and Magnus-matrix routes agree; Artin relations and invalid inputs checked.")
    print("Borromean powers have |mu123| = |k|, with all proper sublinks unlinked.")
    print("Higher commutator tests through eight strands passed.")
