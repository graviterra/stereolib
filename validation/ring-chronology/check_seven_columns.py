"""Check the fourteen-arm equation and a smallest separating sample.

Use Python 3.10 or later. Site 1 is the leftmost printed bit.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import json

WEIGHTS = (5, -13, -31, -9, -9, 5, -19, 45, 33, -13, -59, -7, 43, 33)
SECOND = (1, 13, 3, 27, 7, 13, 15, 41, 15, 67, 19, 35, 19, 41)
# Six readings used in ContactSeven.lean. Find their hidden signs independently.
READINGS = ("0101011", "0010111", "1000010", "1111011", "0100001", "0000101")


def report(row):
    return "".join(str(int(a != b)) for a, b in zip(row[::2], row[1::2]))


def degrees(pinned):
    """Algebraic normal forms over F2 in the first six report bits."""
    values = []
    for i in range(64):
        word = f"{i:06b}{i.bit_count() % 2}"
        values.append(sum((s < 0) << j for j, s in enumerate(pinned[word])))
    for i in range(6):
        for mask in range(64):
            if mask & (1 << i):
                values[mask] ^= values[mask ^ (1 << i)]
    return [max((m.bit_count() for m, v in enumerate(values) if v & (1 << j)),
                default=0) for j in range(14)]


def observe(row, sites):
    return "".join(row[2 * (i - 1):2 * i] for i in sites)


def groups(rows, sites):
    result = defaultdict(list)
    for row in rows:
        result[observe(row, sites)].append(row)
    return result


def wins(rows, sites, remaining):
    """Exact recursion over the first queried site and all nonempty answers."""
    if len(rows) <= 1:
        return True
    if len(rows) > 4 ** remaining:
        return False
    return any(all(wins(part, sites - {i}, remaining - 1)
                   for part in groups(rows, [i]).values())
               for i in sites)


def compare(first):
    second = [x for x in product((1, -1), repeat=14)
              if sum(a * b for a, b in zip(SECOND, x)) == 0]
    assert Counter(map(report, second)) == Counter(map(report, first))
    fmt = lambda x: "".join("+" if t > 0 else "-" for t in x)
    a, b = set(map(fmt, first)), set(map(fmt, second))
    assert len(a | b) == 256
    sites = set(range(1, 8))
    key = lambda s: "".join(map(str, s))
    pairs = list(combinations(sorted(sites), 2))
    missing = {key(s): sorted(set(map("".join, product("+-", repeat=4))) -
                              set(groups(a, s))) for s in pairs}
    missing = {k: v for k, v in missing.items() if v}
    assert missing == {"46": ["+-+-", "-+-+"], "67": ["++--", "--++"]}
    assert all(len(groups(b, s)) == 16 for s in pairs)
    four = list(combinations(sorted(sites), 4))
    choices = [[key(s) for s in four if len(groups(rows, s)) == 128]
               for rows in (a, b)]
    assert list(map(len, choices)) == [5, 7]
    assert not set(choices[0]) & set(choices[1])
    union = sorted(a | b)
    fixed = {n: {key(s): len(groups(union, s))
                 for s in combinations(sorted(sites), n)}
             for n in (4, 5, 6)}
    assert [max(table.values()) for table in fixed.values()] == [182, 250, 256]
    assert [s for s, count in fixed[6].items() if count == 256] == ["123467", "234567"]
    buckets = groups(union, (2, 3, 4, 5))
    strategy = {}
    for answer, rows in buckets.items():
        if len(rows) == 1:
            strategy[answer] = 0
            continue
        extra = 6 if len(groups(rows, [6])) == len(rows) else 7
        assert len(groups(rows, [extra])) == len(rows)
        strategy[answer] = extra
    assert not wins(union, sites, 4)
    # Each state has a short certificate even though no depth-four tree works.
    certified = {part[0] for s in four for part in groups(union, s).values()
                 if len(part) == 1}
    assert certified == set(union)
    return {"second_equation": SECOND, "missing_pairs_A": missing,
            "all_pairs_full_B": True, "four_site_decoders": choices,
            "fixed_union_counts": fixed, "after_2345_stop_or_read": strategy,
            "adaptive_minimum": 5, "states_with_four_site_certificate": len(certified)}


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are active.")
    solutions = {f"{w:07b}": [] for w in range(128)}
    for row in product((1, -1), repeat=14):
        if sum(a * b for a, b in zip(WEIGHTS, row)) == 0:
            solutions[report(row)].append(row)
    pinned = {}
    for word, rows in solutions.items():
        if word.count("1") % 2:
            assert not rows
        else:
            assert len(rows) == 2 and rows[0][0] == 1
            assert rows[1] == tuple(-x for x in rows[0])
            pinned[word] = rows[0]
    sample = [pinned[w] for w in READINGS]
    pairs = list(combinations(range(14), 2))
    for i, j in pairs:
        assert {row[i] * row[j] for row in sample} == {1, -1}
    columns = ["".join(str(int(x != col[0])) for x in col[1:])
               for col in zip(*sample)]
    assert len(set(columns)) == 14
    # With five solutions, 14 distinct normalized columns would omit
    # two distinct four-bit words. Their XOR cannot vanish.
    assert all(row.count(-1) % 2 == 0 for row in pinned.values())
    assert all(sum((n >> k) & 1 for n in range(16)) == 8 for k in range(4))
    assert all(a ^ b for a, b in combinations(range(16), 2))
    assert sum(row[6] < 0 for row in pinned.values()) % 2 == 1
    result = {
        "comparison": compare([x for rows in solutions.values() for x in rows]),
        "equation": WEIGHTS,
        "tested": 2 ** 14,
        "even_words": len(pinned),
        "signings": sum(map(len, solutions.values())),
        "separated_pairs": len(pairs),
        "minimum_rows": 6,
        "sample": {word: "".join("+" if x > 0 else "-" for x in row)
                   for word, row in zip(READINGS, sample)},
        "normalized_columns": columns,
        "arm_7_negative_count": sum(row[6] < 0 for row in pinned.values()),
        "degrees_with_zero_for_constant": degrees(pinned),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
