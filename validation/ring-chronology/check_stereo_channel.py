"""Independent checks of the equal-letter channel and both exact-cover encodings."""

import json
import sys
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import radial_exact_cover as radial
import stereo_channel as channel
from flexible_six import require
from ring_deck_inverse import states


def choices(n):
    for i in range(n + 1):
        yield from combinations(range(n), i)


def words(p):
    return ["".join(bits) for bits in product("01", repeat=p)]


def signed_maps(p):
    for perm in permutations(range(p)):
        for signs in product((-1, 1), repeat=p):
            if all(perm[j] == i and signs[i] == signs[j] for i, j in enumerate(perm)):
                yield [signs[i] * (j + 1) for i, j in enumerate(perm)]


def moments():
    test = json.loads(json.dumps(channel.encode(["101", "110"], [-2, -1, 3])))
    chart = channel.expand(test)
    for template, target in ((False, chart), (True, "".join(map(str, states(chart))))):
        with redirect_stdout(StringIO()) as stream:
            channel.write_word(test, template)
        require(stream.getvalue() == target, "streamed word")
    rng = Random(1933)
    count = maps = 0
    for p in range(1, 6):
        rows = words(p)
        for action in signed_maps(p):
            maps += 1
            X = [rng.choice(rows) for _ in range(rng.randrange(1, 6))]
            coded = channel.encode(X, action)
            for k in (1, 2, 3, 4, 6, 8):
                q = [(rng.randrange(-9, 10), rng.randrange(p)) for _ in range(k)]
                require(
                    channel.read_product(coded, q)
                    == channel.source_product(X, action, q),
                    "channel",
                )
                count += 1
    for data, j in (
        ([], None),
        (["00", "1"], None),
        (["01"], [2, -1]),
        (["11"], [1, 1]),
        (["?"], None),
    ):
        try:
            channel.encode(data, j)
        except ArithmeticError:
            continue
        raise ArithmeticError("invalid channel")
    return {"actions": maps, "queries": count}


def expanded(bits):
    code = channel.encode([bits])
    y = states(channel.expand(code))
    n = len(y)
    direct = {i: 2 * a - y[i - 24] - y[(i + 24) % n] for i, a in enumerate(y)}
    require({i: v for i, v in direct.items() if v} == channel.filtered(code), "filter")
    return int("".join(map(str, y)), 2), n


def measure(packed, score):
    """Only point-occupancy rotations. No use of the filtered decoder."""
    y, n = packed
    result = score["constant"]
    for g, c in score["weights"]:
        require(n == score["marks"] and 0 < 2 * g < n, "lag")
        result += c * (y & ((y << g) | (y >> (n - g)))).bit_count()
    return result


def cover_choices(instance):
    for sub in choices(len(instance["sets"])):
        counts = Counter(j for i in sub for j in instance["sets"][i])
        yield sub, sum((counts[j] - 1) ** 2 for j in instance["universe"])


def panels():
    # Include the two unforced-anchor attacks and a nontrivial feasible case.
    examples = [
        (
            {"universe": [0, 1, 2], "sets": [[0, 1], [1, 2], [0, 2]]},
            [0, 432, 108, 111, 120, 124, 132, 137, 143],
        ),
        ({"universe": [0], "sets": [[0], [0]]}, [0, 96, 24, 25, 28, 31]),
        (
            {
                "universe": list("123456"),
                "sets": list(map(list, ["123", "125", "134", "156", "234"])),
            },
            None,
        ),
    ]
    checked = 0
    for instance, attack in examples:
        compiled = radial.solve(instance)
        panel = compiled["measurements"]
        if attack is not None:
            require(not radial.matches(panel, attack), "orphan incidence accepted")
        else:
            require(compiled["exact_cover"]["cover"] == [3, 4], "known cover")
        score = radial.coded_score(instance)
        for sub, loss in cover_choices(instance):
            bits = "".join(str(int(i in sub)) for i in range(len(instance["sets"])))
            require(measure(expanded(bits), score) == 2 * loss, "cover energy")
            checked += 1
    return checked


def small():
    counts = Counter()
    for k, maxrows in enumerate((3, 3, 2, 1)):
        allrows = list(map(list, choices(k)))
        for r in range(maxrows + 1):
            for rows in product(allrows, repeat=r):
                instance = {"universe": list(range(k)), "sets": list(rows)}
                expected = {sub for sub, c in cover_choices(instance) if c == 0}
                solution = radial.solve(instance)
                require(solution["dihedral_classes"] == len(expected), "cover count")
                panel = solution["measurements"]
                # Derive all candidates solely from the measured zeros and long lag.
                m = panel["marks"]
                end = max(panel["once"])
                forbidden = {d for a, b in panel["zero_runs"] for d in range(a, b + 1)}

                def gap(i, j, m=m):
                    return min((i - j) % m, (j - i) % m)

                bank = [
                    x
                    for x in range(m)
                    if x not in (0, end)
                    and all(gap(x, a) not in forbidden for a in (0, end))
                ]
                found = Counter()
                for sub in choices(len(bank)):
                    counts["supports"] += 1
                    points = [0, end, *(bank[i] for i in sub)]
                    hist = Counter(gap(i, j) for i, j in combinations(points, 2))
                    passed = forbidden.isdisjoint(hist) and all(
                        hist[d] == 1 for d in panel["once"]
                    )
                    require(radial.matches(panel, points) == passed, "histogram")
                    if passed:
                        cov = tuple(radial.decode(instance, points))
                        found[cov] += 1
                        for e in (1, -1):
                            shifted = [(37 + e * x) % m for x in points]
                            require(
                                tuple(radial.decode(instance, shifted)) == cov,
                                "registration",
                            )
                require(
                    found == Counter({sub: 2 for sub in expected}),
                    "unexpected solutions",
                )
                counts["covers"] += len(expected)
                counts["instances"] += 1
    return counts


def parity():
    # XOR on three bits. The fourth bit stores the conjunction of the first two.
    # The nonnegative quadratic vanishes precisely at satisfying assignments.
    q = channel.pair_score(
        4,
        0,
        {
            (0,): 1,
            (1,): 1,
            (2,): 1,
            (3,): 7,
            (0, 1): 3,
            (0, 2): -2,
            (1, 2): -2,
            (0, 3): -6,
            (1, 3): -6,
            (2, 3): 4,
        },
    )
    result = {}
    for row in words(4):
        a, b, c, t = map(int, row)
        loss = (a + b - 2 * t - c) ** 2 + a * b - 2 * t * (a + b) + 3 * t
        score = measure(expanded(row), q)
        require(
            score == 2 * loss and (score == 0) == (t == a * b and c == a ^ b), "parity"
        )
        result[row] = score
    return {"panel": q, "scores": result}


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "moments": moments(),
                "small": small(),
                "cover_rows": panels(),
                "parity": parity(),
            },
            indent=2,
        )
    )
