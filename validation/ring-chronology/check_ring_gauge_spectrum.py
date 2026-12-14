"""Replay minimum-fibre calculations against exhaustive sign tables and large controls."""

import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from random import Random

from check_seven_sections import FIRST, SECOND

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_gauge_spectrum import analyze


def require(condition):
    if not condition:
        raise AssertionError("Minimum-fibre verification failed")


def affine(origin, directions):
    values = {origin}
    for x in directions:
        values |= {v ^ x for v in values}
    return values


def rank(rows):
    basis = {}
    for row in rows:
        r = list(map(Fraction, row))
        for i in sorted(basis):
            if r[i]:
                r = [a - r[i] * b for a, b in zip(r, basis[i], strict=True)]
        if any(r):
            pivot = next(i for i, a in enumerate(r) if a)
            basis[pivot] = [a / r[pivot] for a in r]
    return len(basis)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def direct(width, directions, observations, equations, origin=0):
    result = analyze(width, directions, observations, equations, origin=origin)
    candidates = affine(origin, directions)

    def reading(x):
        return tuple((x & m).bit_count() % 2 for m in observations)

    def signs(x):
        return tuple(1 - 2 * (x >> i & 1) for i in range(width))

    fibres = defaultdict(set)
    for x in candidates:
        fibre = fibres[reading(x)]
        if not x & 1 and all(dot(a, signs(x)) == 0 for a in equations):
            fibre.add(x)
    k = min(map(len, fibres.values()))
    require(result.minimum == k and result.words == len(fibres))
    require(2 * result.choices * result.words == len(candidates))
    require(result.uniform == (len(set(map(len, fibres.values()))) == 1))
    require(result.witness in candidates and not result.witness & 1)
    at = fibres[reading(result.witness)]
    require(len(at) == k and (not k or result.witness in at))
    points = [x for fibre in fibres.values() if len(fibre) == k for x in fibre]
    diffs = [x ^ result.witness for x in points]
    if points:
        diffs.append((1 << width) - 1)
    require(affine(0, result.directions) == affine(0, diffs))
    require(len(affine(0, diffs)) == 1 << len(result.directions))
    rows = [signs(x) for x in points]
    require(
        rank(rows)
        == len(result.rows)
        == rank(result.rows)
        == rank(rows + list(result.rows))
    )
    if result.normal is not None:
        require(result.odd_point is None and len(result.normal) == width)
        require(all(x % 2 for x in result.normal))
        require(all(dot(result.normal, s) == 0 for s in rows))
    else:
        require(sum(result.odd_point) % 2 == 1)
        require(rank(rows + [result.odd_point]) == len(result.rows))
    return result


def small():
    rng = Random(57323)
    counts = Counter()
    for _ in range(500):
        n = rng.randrange(1, 10)
        full = (1 << n) - 1
        directions = [full] + [rng.getrandbits(n) for _ in range(rng.randrange(n + 2))]
        observations = [rng.getrandbits(n) for _ in range(rng.randrange(n + 1))]
        observations = [x ^ (x.bit_count() % 2) for x in observations]
        equations = [
            [rng.randrange(-2, 3) for _ in range(n)]
            for _ in range(rng.choice((0, 1, 1, 2)))
        ]
        result = direct(n, directions, observations, equations, rng.getrandbits(n))
        counts[result.minimum] += 1
    # A fibre with three solutions up to reversal requires the third layer.
    require(direct(4, (1, 2, 4, 8), (), [(1, 1, 1, 1)]).minimum == 3)
    for inputs in (
        (0, [], [], []),
        (2, [1], [], []),
        (2, [3], [2], []),
        (2, [3], [], [(1,)]),
        (2, [3], [], [(1, 0.5)]),
        (2, [3, 4], [], []),
    ):
        try:
            analyze(*inputs)
        except ValueError:
            continue
        raise AssertionError("Invalid model accepted")
    return dict(sorted(counts.items()))


def partition(n, exceptional):
    # Candidate signs p_i=x_i, q_i=h*x_(i+1), product of readings positive.
    require(n >= 4 and n % 2 == 0)
    weights = [1 << i for i in range(n - 1)] + [exceptional]
    equation = [0] * (2 * n)
    directions = []
    for i, weight in enumerate(weights):
        p = 2 * i
        q = (p - 1) % (2 * n)
        equation[p], equation[q] = weight, -weight
        directions.append((1 << p) | (1 << q))
    directions.append(sum(2 << (2 * i) for i in range(n)))
    return 2 * n, directions, [3 << (2 * i) for i in range(n)], [equation]


def describe(result):
    return {
        "readings": result.words,
        "candidates_per_reading": result.choices,
        "minimum": result.minimum,
        "uniform": result.uniform,
        "spectrum_terms": result.spectrum_size,
        "binary_rank": len(result.directions),
        "real_rank": len(result.rows),
        "odd_point_sum": sum(result.odd_point) if result.odd_point else None,
    }


def rare():
    for n in (4, 6, 8):
        for unique in (False, True):
            model = partition(n, (1 << (n - 1)) - 1 + unique)
            result = direct(*model)
            require(result.uniform == unique and result.minimum == 1)
    model = partition(20, (1 << 19) - 1)
    result = analyze(*model)
    require(result.minimum == 1 and result.uniform is None)
    resolved = analyze(*model, uniform_rank_limit=19)
    require(resolved.uniform is False)
    return {"default": describe(result), "rank_19": describe(resolved)}


def extend(width, directions, pairs, equations, n):
    """Subdivide the first observed pair by independent equal-sign links."""
    extra = n - len(pairs)
    require(extra >= 0)
    left, right = pairs[0]
    observations = []
    for j in range(extra):
        k = width + 2 * j
        observations.append((1 << left) | (1 << k))
        directions.append(3 << k)
        left = k + 1
    observations.append((1 << left) | (1 << right))
    observations.extend((1 << i) | (1 << j) for i, j in pairs[1:])
    return (
        width + 2 * extra,
        directions,
        observations,
        [list(a) + [0] * (2 * extra) for a in equations],
    )


def hyperplane(weights, n):
    candidates = [1 ^ (1 << i) for i in range(1, 14)]
    pairs = [(i, i + 1) for i in range(0, 14, 2)]
    model = extend(14, candidates, pairs, [weights], n)
    solution = analyze(*model)
    require(solution.minimum == 1 and solution.uniform is True)
    require(solution.words == 1 << (n - 1) and solution.choices == 64)
    require(len(solution.rows) == len(solution.directions) == n + 6)
    require(solution.normal is not None and all(x % 2 for x in solution.normal))
    require(
        all(
            solution.normal[i] * weights[0] == solution.normal[0] * w
            for i, w in enumerate(weights)
        )
    )
    require(
        all(
            solution.normal[i] + solution.normal[i + 1] == 0
            for i in range(14, model[0], 2)
        )
    )
    # The other parity is impossible directly: an odd indicator changes the
    # score of the positive signing by 2 mod 4 since every weight is odd.
    require(all(w % 2 for w in weights) and sum(weights) % 4 == 0)
    if n == 7:
        holes = analyze(*model, origin=1)
        require(holes.minimum == 0 and holes.uniform is True)
        require(
            solution.normal == tuple(weights)
            or solution.normal == tuple(-x for x in weights)
        )
    return describe(solution)


def hidden(n):
    # The twelve-arm example has four unobserved arms. The last eight
    # arms read the even four-bit words. The six indicator directions
    # plus reversal are its binary affine hull.
    columns = (0, 1, 2, 3, 4, 9, 30, 47, 53, 19, 56, 34)
    directions = [4095] + [
        sum((v >> i & 1) << j for j, v in enumerate(columns)) for i in range(6)
    ]
    equations = [
        (2, 2, -2, 0, -1, -2, 1, 1, -1, 0, 0, 0),
        (0, 2, 0, 0, -1, -1, 1, 0, 0, -1, 0, 0),
        (2, 2, 0, -2, -2, -1, 1, 1, 0, 0, -1, 0),
        (2, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, -1),
    ]
    model = extend(12, directions, [(i, i + 1) for i in range(4, 12, 2)], equations, n)
    answer = direct(*model) if n == 4 else analyze(*model)
    require(answer.words == 1 << (n - 1) and answer.choices == 8)
    require(answer.uniform is True and answer.minimum == 1)
    require(len(answer.directions) == n + 3 and len(answer.rows) == n + 4)
    require(answer.odd_point is not None and sum(answer.odd_point) % 2 == 1)
    require(all(dot(row, answer.odd_point) == 0 for row in model[3]))
    require(
        all(
            answer.odd_point[i] == answer.odd_point[i + 1]
            for i in range(12, model[0], 2)
        )
    )
    return describe(answer)


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "seeded_counts": small(),
                "partition": rare(),
                "seven_A": hyperplane(FIRST, 7),
                "seven_B": hyperplane(SECOND, 7),
                "long_A": hyperplane(FIRST, 128),
                "hidden": hidden(4),
                "long_hidden": hidden(128),
            },
            indent=2,
        )
    )
