"""Compare the endpoint quotient with direct all-odd coefficient searches."""

import json
import random
import sys
from collections import Counter, defaultdict
from itertools import chain, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_endpoint_reciprocity import analyze


def _families(n):
    buckets = defaultdict(list)
    for row in range(1 << (2 * n - 1)):
        if row.bit_count() % 2 == 0:
            word = sum((((row >> (2 * i)) & 3) in (1, 2)) << i for i in range(n))
            buckets[word].append(row)
    return list(buckets.values())


def _nonempty(rows):
    for mask in range(1, 1 << len(rows)):
        yield [row for i, row in enumerate(rows) if mask >> i & 1]


def _brute(n):
    # Odd coefficients are +/-1 modulo four. Adding four to one
    # coefficient can remove a common residue of four modulo eight.
    permitted = {}
    for row in range(1 << (2 * n - 1)):
        if row.bit_count() % 2:
            continue
        by_score = defaultdict(int)
        for w in range(1 << (2 * n)):
            score = (2 * n - 2 * (w ^ row).bit_count()) % 8
            if score in (0, 4):
                by_score[score] |= 1 << w
        permitted[row] = (by_score[0], by_score[4])
    return permitted


def _check(n, trials):
    legal = _brute(n)
    counts = Counter()
    for rows in trials:
        result = analyze(n, rows)
        zero, four = legal[rows[0]]
        for x in rows[1:]:
            a, b = legal[x]
            zero &= a
            four &= b
        if result.passed != bool(zero | four):
            raise ArithmeticError((n, rows, result))
        if result.conflict:
            u, v = result.conflict
            # Check the obstruction itself using the full difference space.
            full = (1 << (2 * n)) - 1
            span = {0, full}
            for row in rows:
                span.update({x ^ row ^ rows[0] for x in span})
            gauges = [x for x in span if not ((x ^ (x >> 1)) & (full // 3))]
            if any(
                d not in span or any((d & g).bit_count() % 2 for g in gauges)
                for d in (u, v)
            ):
                raise ArithmeticError("Conflict is outside the neutral space")
            if (u & v).bit_count() % 2 != 1:
                raise ArithmeticError("Neutral changes must have odd intersection")
            counts["nonorthogonal"] += 1
        elif not result.passed:
            counts["no_linear_form"] += 1
        else:
            for p in result.points:
                if (
                    (p & result.form).bit_count()
                    + (p & (p >> result.excess)).bit_count()
                ) % 2:
                    raise ArithmeticError("Wrong form")
            counts["pass"] += 1
    return dict(counts)


def _examples():
    examples = []
    for variant in (0, 1):
        rows = []
        for i, j, k in product(range(2), repeat=3):
            g = (j * k, i * k, i * j) if variant else (i * k ^ k, i * j ^ i, j * k ^ j)
            h = (g[0] ^ j ^ k, g[1] ^ k, g[2], 0)
            x = (i, j, k, i ^ j ^ k)
            rows.append(
                sum(
                    (a + 2 * (a ^ b)) << (2 * t)
                    for t, (a, b) in enumerate(zip(h, x, strict=True))
                )
            )
        result = analyze(4, rows)
        if result.excess != 3 or result.conflict or result.passed == bool(variant):
            raise ArithmeticError("Expected one pass and one quadratic failure")
        rows_alt = [(v ^ 255 if a % 2 else v) for a, v in enumerate(reversed(rows))]
        if analyze(4, rows_alt) != result or analyze(4, rows_alt + rows) != result:
            raise ArithmeticError("Ordering, repetition or reversal changed the answer")
        examples.append({"signs": rows, "excess": result.excess, "pass": result.passed})
    return examples


def main():
    exhaustive = {}
    for n in (1, 2, 3):
        trials = (
            list(chain.from_iterable(blocks))
            for blocks in product(*map(_nonempty, _families(n)))
        )
        exhaustive[n] = _check(n, trials)
    rng = random.Random(30814)

    def sample():
        for n in (4, 5):
            families = _families(n)
            yield (
                n,
                _check(
                    n,
                    (
                        [
                            r
                            for choices in families
                            for r in rng.sample(
                                choices, 1 + (rng.randrange(3) if i % 2 else 0)
                            )
                        ]
                        for i in range(1000)
                    ),
                ),
            )

    for invalid in ([], [0, 3], [1], [-1], [16], [False]):
        try:
            analyze(2, invalid)
        except ValueError:
            continue
        raise ArithmeticError("Invalid input accepted")
    print(
        json.dumps(
            {
                "exhaustive": exhaustive,
                "sample": dict(sample()),
                "examples": _examples(),
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
