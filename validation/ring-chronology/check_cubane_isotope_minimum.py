"""Classify chiral cubane vertex colourings and deletion-minimal binary layers.

Each channel is a fully specified binary subset of the eight cube vertices.
Layer order is immaterial only for counting the deletion property. The
molecular interpretation assigns different channels to different arm depths.
Uses only the Python standard library.
"""
import csv
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, permutations, product
from operator import and_
from pathlib import Path

EVEN_VERTICES = (0, 3, 5, 6)
FULL = 255
DIAGONALS = tuple((1 << i) | (1 << (i ^ 7)) for i in EVEN_VERTICES)
TETRAHEDRON = sum(1 << i for i in EVEN_VERTICES)


def cube_actions():
    """48 signed axis permutations, indexed by orientation reversal."""
    actions = ([], [])
    for axes in permutations(range(3)):
        inversions = sum(a > b for a, b in combinations(axes, 2))
        for flips in range(8):
            action = tuple(flips ^ sum(((v >> axis) & 1) << i for i, axis in enumerate(axes))
                           for v in range(8))
            actions[(inversions + flips.bit_count()) % 2].append(action)
    assert len(set(actions[0] + actions[1])) == 48 and len(actions[1]) == 24
    return actions


def transport(layer, action):
    return sum(1 << target for i, target in enumerate(action) if layer & (1 << i))


def achiral_by_diagonals(word):
    """Apply the diagonal-sign criterion to arbitrary hashable scalar labels."""
    pairs = {(word[i], word[i ^ 7]) for i in EVEN_VERTICES}
    if len(pairs) < 4:
        return True
    if any((b, a) not in pairs for a, b in pairs):
        return False
    # Reversal interchanges one pair of diagonals for each two off-diagonal rows.
    transpositions = sum(a != b for a, b in pairs) // 2
    return transpositions % 2 == 0


def achiral_with_mirror_types(word, mirror):
    """Allow a substituent type to exchange with its enantiomer on reflection.

    mirror is an involution on the type alphabet, including any opposite
    hand absent from the molecule. All choices of reference tetrahedron give
    the same result. An achiral label has mirror[label] == label.
    """
    rows = [(word[i], word[i ^ 7]) for i in EVEN_VERTICES]
    counts = Counter(rows)
    for swap in (False, True):
        target = [(mirror[a], mirror[b]) for a, b in rows]
        if swap:
            target = [(b, a) for a, b in target]
        if Counter(target) != counts:
            continue
        if len(counts) < 4:
            # Two coincident rows allow either parity of matching permutation.
            return True
        moved = sum(row != other for row, other in zip(rows, target, strict=True))
        odd = (moved // 2) % 2 == 1
        if odd != swap:
            return True
    return False


def involutions(size):
    """All decompositions of a labelled alphabet into fixed points and pairs."""
    def complete(remaining, image):
        if not remaining:
            yield tuple(image)
            return
        a, *others = remaining
        yield from complete(others, image)
        for b in others:
            image[a], image[b] = b, a
            yield from complete([c for c in others if c != b], image)
            image[a], image[b] = a, b

    yield from complete(list(range(size)), list(range(size)))


def equality_patterns(prefix=(0,)):
    """Enumerate set partitions of eight sites, fixing labels by first appearance."""
    if len(prefix) == 8:
        yield prefix
    else:
        for colour in range(max(prefix) + 2):
            yield from equality_patterns(prefix + (colour,))


def check_all_colours(improper):
    tally = Counter()
    for word in equality_patterns():
        direct = any(all(word[i] == word[j] for i, j in enumerate(g)) for g in improper)
        assert achiral_by_diagonals(word) == direct, word
        tally[direct] += 1
    assert sum(tally.values()) == 4140
    return tally


def check_mirror_types(improper):
    # An absent mirror type rules out superposition as soon as that type occurs.
    # For closed alphabets we visit every equality partition and every
    # possible mirror involution on its observed types.
    palettes = {n: list(involutions(n)) for n in range(1, 9)}
    tally = Counter()
    for word in equality_patterns():
        n = max(word) + 1
        reflected_words = {tuple(word[j] for j in g) for g in improper}
        for mirror in palettes[n]:
            direct = tuple(mirror[a] for a in word) in reflected_words
            assert achiral_with_mirror_types(word, mirror) == direct, (word, mirror)
            tally[direct] += 1
    for word, expected in [((0, 0, 0, 1, 2, 0, 0, 3), False),
                           ((0, 0, 0, 0, 0, 1, 2, 3), True)]:
        assert achiral_with_mirror_types(word, (0, 2, 1, 3)) == expected
        assert achiral_by_diagonals(word) != expected
    assert not achiral_with_mirror_types((0,) * 8, (1, 0))
    return tally


def check_marked_cage(proper):
    # Place one of each opposite arm and a fixed F on distinct sites.
    # The other five vertices bear H. These are Fujita's 5+1+1+1 controls.
    orbits = set()
    for a, b, marker in permutations(range(8), 3):
        word = [0] * 8
        word[a], word[b], word[marker] = 1, 2, 3
        orbits.add(min(tuple(word[i] for i in g) for g in proper))
    results = Counter((achiral_by_diagonals(w), achiral_with_mirror_types(w, (0, 2, 1, 3)))
                      for w in orbits)
    assert results == {(True, False): 6, (False, True): 4, (False, False): 4}
    # Odd order of the proper stabilizer at vertex 7 excludes overlap even
    # with repeated hands, as long as at least one chiral ligand is present.
    all_markings = Counter()
    for seven in product((0, 1, 2), repeat=7):
        if any(seven):
            w = seven + (3,)
            all_markings[achiral_by_diagonals(w), achiral_with_mirror_types(w, (0, 2, 1, 3))] += 1
    assert all_markings == {(False, False): 1488, (True, False): 674, (False, True): 24}
    print("14 marked-cage rotation classes: six scalar-only achiral, "
          "four mirror-aware-only achiral, four chiral in both comparisons")


def minimal_families(stabilizers, size):
    # An identical set of surviving symmetries in two layers makes one redundant.
    # All proper deletions must retain a witness; zero surviving maps means chiral.
    all_improper = (1 << 24) - 1
    for keys in combinations(stabilizers, size):
        if reduce(and_, keys, all_improper):
            continue
        if all(reduce(and_, keys[:i] + keys[i + 1:], all_improper) for i in range(size)):
            yield from product(*(stabilizers[key] for key in keys))


def predicted_four_families():
    """Two geometric constructions, with independent complements of the layers."""
    bases = [(TETRAHEDRON, *three) for three in combinations(DIAGONALS, 3)]
    for first, second in combinations(DIAGONALS, 2):
        for other in set(DIAGONALS) - {first, second}:
            bases.append((TETRAHEDRON, first, second, first | other))
    return {tuple(sorted(mask ^ flip for mask, flip in zip(base, flips, strict=True)))
            for base in bases for flips in product((0, FULL), repeat=4)}


def census(proper, improper):
    by_stabilizer = defaultdict(list)
    for layer in range(256):
        key = sum(1 << i for i, g in enumerate(improper) if transport(layer, g) == layer)
        by_stabilizer[key].append(layer)
    four = set()
    for size, (expected_count, expected_minimum) in enumerate(
            ((24, 4), (15792, 3), (33216, 3), (256, 10)), start=1):
        costs = Counter()
        for layers in minimal_families(by_stabilizer, size):
            costs[sum(mask.bit_count() for mask in layers)] += 1
            if size == 4:
                four.add(tuple(sorted(layers)))
        assert (sum(costs.values()), min(costs)) == (expected_count, expected_minimum)
        print(f"{size} layers: {sum(costs.values())} minimal families, "
              f"minimum {min(costs)} marks in {costs[min(costs)]} families")
    assert four == predicted_four_families()
    # Ordered depth assignments have trivial stabilizer, so each proper orbit
    # has 24 members. Central inversion pairs those orbits without fixed points.
    for layers in four:
        assert sum(all(transport(s, g) == s for s in layers) for g in proper) == 1
    assert sum(sum(s.bit_count() for s in q) == 10 for q in four) == 8
    return four


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tsv", type=Path, help="write all 256 minimal four-layer mask sets")
    args = parser.parse_args()
    proper, improper = cube_actions()
    tally = check_all_colours(improper)
    print(f"4,140 equality patterns: {tally[True]} achiral, {tally[False]} chiral "
          "(patterns on indexed vertices)")
    with_mirrors = check_mirror_types(improper)
    print(f"{with_mirrors.total():,} equality patterns with closed mirror alphabets: "
          f"{with_mirrors[True]} achiral, {with_mirrors[False]} chiral")
    check_marked_cage(proper)
    four = census(proper, improper)
    if args.tsv:
        with args.tsv.open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(("mask_a", "mask_b", "mask_c", "mask_d", "total_marks"))
            for layers in sorted(four):
                writer.writerow((*layers, sum(mask.bit_count() for mask in layers)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this verification.")
    main()
