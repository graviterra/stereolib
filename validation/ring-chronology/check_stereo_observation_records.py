"""Compare rank-flat counts with explicit feature tables and independent cylinders."""
import random
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_observation_records import affine_records, table_records


def rows_for(columns, offset):
    bits = max(columns, default=0).bit_length()
    words = {tuple(str(((c & x).bit_count() ^ (offset >> i)) & 1) for i, c in enumerate(columns))
             for x in range(1 << bits)}
    return list(map(list, words))


def direct(rows, domains):
    supports = {frozenset(i for i, row in enumerate(rows)
                          if all(v is None or v == row[j] for j, v in enumerate(record)))
                for record in product(*[[None, *d] for d in domains])}
    # Independent local incidence count, including indistinguishable realizations.
    weights = Fraction(0)
    for i, row in enumerate(rows):
        local = set()
        for mask in range(1 << len(row)):
            local.add(frozenset(j for j, other in enumerate(rows)
                                if all(v == other[k] for k, v in enumerate(row) if (mask >> k) & 1)))
        assert local == {s for s in supports if i in s}
        weights += sum(Fraction(1, len(s)) for s in local)
    assert weights == len(supports - {frozenset()})
    return dict(Counter(map(len, supports)))


def main():
    rng = random.Random(552011)
    for width in range(7):
        for _ in range(15):
            columns = [rng.randrange(8) for _ in range(width)]
            rows = rows_for(columns, rng.randrange(1 << width))
            domains = [["0", "1"] for _ in columns]
            assert affine_records(columns) == table_records(rows, domains) == direct(rows, domains)
    assert table_records([[], []]) == {2: 1}
    assert affine_records([3]) == {1: 2, 2: 1}
    assert table_records([["0"], ["1"], ["1"], ["0"]]) == {2: 2, 4: 1}
    rows = [["cis","1"],["cis","1"],["trans","2"]]
    domains = [["cis","trans","absent"],["1","2"]]
    assert table_records(rows, domains) == direct(rows, domains)
    for n in range(3, 11):
        edges = list(zip(range(n), [*range(1,n), 0]))
        columns = [(1 << i) | (1 << j) for i, j in edges]
        assert sum(affine_records(columns).values()) == 3 ** n - (n + 1) * 2 ** (n - 1) + 1
    k4 = [(1 << i) | (1 << j) for i, j in combinations(range(4), 2)]
    assert affine_records(k4) == {0: 1, 1: 8, 2: 28, 4: 12, 8: 1}
    print("105 affine models through 6 coordinates matched direct cylinder and local fibre counts.")
    print("Eight cycle lengths matched the closed form. K4 cut model: 50 records, including empty.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
