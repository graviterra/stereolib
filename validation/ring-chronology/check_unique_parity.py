"""Exhaust the sign spans giving a unique lift of every odd word.

The reference reading is forbidden. Singleton lifts generate a graph
a = S b in the half-sum, half-difference coordinates. A state in the
search is a quotient of a - S b. Each projective line in the quotient
is labeled by the words that adjoining the line would admit. A negative
label rules out that line permanently. All arithmetic is integral.
"""

import argparse
import json
from collections import Counter
from itertools import permutations, product
from math import gcd


def matrices(n):
    """Normalize the first row and column, then every relabeling of sites."""
    pairs = tuple((i, j) for i in range(1, n) for j in range(1, n) if i != j)
    tail = len(pairs) - 1
    seen = set()
    for code in range(1 << tail):
        if code in seen:
            continue
        s = [[int(i != j) for j in range(n)] for i in range(n)]
        for k, (i, j) in enumerate(pairs[1:]):
            if (code >> k) & 1:
                s[i][j] = -1
        before = len(seen)
        for p in permutations(range(n)):
            first = p[0]
            # Including the first internal pair fixes the overall sign.
            flip = s[p[1]][p[2]] * s[p[1]][first] * s[first][p[2]]
            key = 0
            for k, (i, j) in enumerate(pairs[1:]):
                a, b = p[i], p[j]
                if s[a][b] * s[a][first] * s[first][b] != flip:
                    key |= 1 << k
            seen.add(key)
        assert code in seen
        yield tuple(map(tuple, s)), len(seen) - before
    assert len(seen) == 1 << tail


def signings(n):
    """Bits of the word specify which arm pairs are opposite."""
    for word in range(1 << n):
        label = (1 << word) if word.bit_count() % 2 else -1
        for signs in product((1, -1), repeat=n - 1):
            a, b = [], []
            for i, sign in enumerate((1, *signs)):
                opposite = word >> i & 1
                a.append(0 if opposite else sign)
                b.append(sign if opposite else 0)
            yield label, tuple(a), tuple(b)


def merge(left, right):
    """Two lifts of the same word or one forbidden lift veto the line."""
    return -1 if left < 0 or right < 0 or left & right else left | right


def line(vector):
    divisor = gcd(*vector)
    if not divisor:
        return ()
    if next(x for x in vector if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in vector)


def group(entries):
    rays = {}
    for label, vector in entries:
        ray = line(vector)
        rays[ray] = merge(rays.get(ray, 0), label)
    return rays


def project(rays, pivot):
    """Adjoin one line and identify all rays that now coincide."""
    j = next(i for i, a in enumerate(pivot) if a)
    scale = pivot[j]
    shortened = pivot[:j] + pivot[j + 1 :]
    for vector, label in rays.items():
        if vector == pivot:
            continue
        x = vector[j]
        rest = vector[:j] + vector[j + 1 :]
        yield (
            label,
            tuple(scale * a - x * b for a, b in zip(rest, shortened, strict=True)),
        )


def search(rays, missing, depth, visited, finished):
    visited[depth] += 1
    if not missing:
        finished[depth] += 1
        return
    options = {}
    mask = missing
    while mask:
        bit = mask & -mask
        options[bit] = []
        mask ^= bit
    for ray, label in rays.items():
        if label < 0 or (label & missing) != label:
            continue
        while label:
            bit = label & -label
            options[bit].append(ray)
            label ^= bit
    choices = min(options.values(), key=len)
    for ray in choices:
        rest = missing ^ rays[ray]
        if rest:
            child = group(project(rays, ray))
            assert () not in child
        else:
            child = {}
        search(child, rest, depth + 1, visited, finished)


def verify(n):
    entries = list(signings(n))
    assert len(entries) == 1 << (2 * n - 1)
    goal = sum(1 << w for w in range(1 << n) if w.bit_count() % 2)
    visited, finished = Counter(), Counter()
    total = 0
    for s, size in matrices(n):
        total += size
        images = {
            b: tuple(sum(x * y for x, y in zip(row, b, strict=True)) for row in s)
            for b in {item[2] for item in entries}
        }
        rays = group(
            (label, tuple(x - y for x, y in zip(a, images[b], strict=True)))
            for label, a, b in entries
        )
        present = rays.pop(())
        assert present >= 0 and all(present & (1 << (1 << j)) for j in range(n))
        search(rays, goal ^ present, 0, visited, finished)
    assert total == 1 << ((n - 1) * (n - 2) - 1)
    assert finished == {0: 1}, (n, finished)
    return {
        "sites": n,
        "normalized_matrices": total,
        "states_by_depth": [visited[i] for i in range(max(visited) + 1)],
        "completions": dict(finished),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-sites", type=int, choices=(3, 4, 5, 6), default=5)
    args = parser.parse_args()
    print(json.dumps([verify(n) for n in range(3, args.max_sites + 1)], indent=2))
