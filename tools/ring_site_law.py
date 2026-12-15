"""Realize an exact marginal on a proper subset of observed sign pairs.

Input is a JSON histogram of strings of adjacent +/- pairs with integral
weights. Output uses the negative row supports of ring_lattice_family.py.
Select sites with the indices in 'sites' in either list of 'readings'.
"""

import argparse
import json
from dataclasses import asdict, dataclass, replace
from math import gcd
from pathlib import Path

if __package__:
    from .ring_lattice_family import Column, Family, Pair, construct
else:
    from ring_lattice_family import Column, Family, Pair, construct


def products(word: str) -> int:
    return sum((word[i] != word[i + 1]) << (i // 2) for i in range(0, len(word), 2))


@dataclass(frozen=True)
class Law:
    sites: int
    exponent: int
    # Sorted representatives of opposite pairs, with their primitive weights.
    orbits: tuple[tuple[str, int], ...]

    @classmethod
    def from_counts(cls, counts: dict[str, int]) -> "Law":
        if not isinstance(counts, dict) or not counts:
            raise ValueError("provide a nonempty object of sign words and counts")
        if any(type(c) is not int or c < 0 for c in counts.values()):
            raise ValueError("counts must be nonnegative integers")
        widths = {
            len(s) if isinstance(s, str) and not set(s) - set("+-") else 0
            for s in counts
        }
        if len(widths) != 1 or 0 in widths or next(iter(widths)) % 2:
            raise ValueError(
                "words must consist of the same positive number of +/- pairs"
            )
        m = widths.pop() // 2
        divisor = gcd(*counts.values())
        if not divisor:
            raise ValueError("total weight must be positive")
        size = sum(counts.values()) // divisor
        if size & (size - 1):
            raise ValueError("probabilities must be dyadic")
        hist: dict[int, int] = {}
        representatives = []
        switch = str.maketrans("+-", "-+")
        for s, c in sorted(counts.items()):
            if not c:
                continue
            if counts.get(s.translate(switch)) != c:
                raise ValueError(
                    "weights must be invariant under simultaneous reversal"
                )
            if s[0] == "+":
                r = products(s)
                hist[r] = hist.get(r, 0) + c
                representatives.append((s, c // divisor))
        if len(hist) != 1 << m or len(set(hist.values())) != 1:
            raise ValueError(
                "the joint distribution of the pair products must be uniform"
            )
        return cls(m, size.bit_length() - 1, tuple(representatives))

    def schedule(self) -> list[str]:
        """The low m bits select products, then h bits select a conditional orbit."""
        ordered = sorted(self.orbits, key=lambda t: products(t[0]))
        choices = [s for s, weight in ordered for _ in range(weight)]
        rows = 1 << (self.exponent - 1)
        stride = rows >> self.sites
        return [
            choices[(i % (1 << self.sites)) * stride + (i >> self.sites)]
            for i in range(rows)
        ]


@dataclass(frozen=True)
class Table:
    rows: int
    columns: tuple[Column, ...]
    readings: tuple[tuple[Pair, ...], ...]


def minimum_table(law: Law) -> Table:
    """Use exactly q sites. The two anchors and singleton supports force fullness."""
    schedule = law.schedule()
    n, m = len(schedule), law.sites
    columns = [
        tuple(i for i, s in enumerate(schedule) if s[j] == "-") for j in range(2 * m)
    ]
    for j in range(m, law.exponent - 1):
        columns.extend(((), tuple(i for i in range(n) if i & (1 << j))))
    columns.extend(((), tuple(i for i in range(n) if i.bit_count() % 2)))
    # One entry per row in the singleton columns, canceled by the negative anchor.
    columns.extend(((), tuple(range(n))))
    columns.extend((i,) for i in range(n))
    pairs = tuple((2 * j, 2 * j + 1) for j in range(law.exponent))
    return Table(n, tuple(columns), (pairs,))


def selected_sites(law: Law) -> tuple[int, ...]:
    """Do not consume the site at index 2, used for the character switch."""
    return tuple(j if j < 2 else j + 1 for j in range(law.sites))


def with_quotient(
    law: Law,
    orders: tuple[int, ...],
    total: int = 0,
    visible: tuple[int, int] = (0, 0),
    *,
    min_blocks: int = 0,
    max_rows: int | None = None,
) -> Family:
    """Keep every group relation and every pair product, replacing only neutral arms."""
    family = construct(
        orders,
        total,
        visible,
        min_blocks=max(min_blocks, 1 << max(0, law.exponent - 4)),
        max_rows=max_rows,
    )
    columns = list(family.columns)
    sequence = law.schedule()
    sites = selected_sites(law)
    # Reuse the actual product columns for both the selected sites and the selector bits.
    labels = [0] * family.rows
    available = [j for j in range(len(family.readings[0]) - 1) if j != 2]
    for bit, j in enumerate(available[: law.exponent - 1]):
        a, b = family.readings[0][j]
        for i in set(columns[a]) ^ set(columns[b]):
            labels[i] |= 1 << bit
    for k, j in enumerate(sites):
        for side, col in enumerate(family.readings[0][j]):
            columns[col] = tuple(
                i
                for i, label in enumerate(labels)
                if (sequence[label][2 * k + side] == "-") ^ bool(i & 4)
            )
    return replace(family, columns=tuple(columns))


def histogram(items: list[tuple[str, int]]) -> dict[str, int]:
    if len(dict(items)) != len(items):
        raise ValueError("duplicate word in histogram")
    return dict(items)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("histogram", type=Path)
    parser.add_argument(
        "--orders",
        type=int,
        nargs="*",
        help="pad for a prescribed lattice group, possibly trivial",
    )
    parser.add_argument("--total", type=int, default=0)
    parser.add_argument("--visible", type=int, nargs=2, default=(0, 0))
    parser.add_argument(
        "--max-rows",
        type=int,
        default=65536,
        help="maximum representative rows for explicit expansion",
    )
    args = parser.parse_args()
    try:
        law = Law.from_counts(
            json.loads(args.histogram.read_text(), object_pairs_hook=histogram)
        )
        if args.orders is None:
            if args.total or any(args.visible):
                raise ValueError("character options require --orders")
            if 1 << (law.exponent - 1) > args.max_rows:
                raise ValueError("minimum table exceeds --max-rows")
            table = minimum_table(law)
            sites = tuple(range(law.sites))
        else:
            family = with_quotient(
                law,
                tuple(args.orders),
                args.total,
                tuple(args.visible),
                max_rows=args.max_rows,
            )
            table = Table(family.rows, family.columns, family.readings)
            sites = selected_sites(law)
        print(
            json.dumps(
                dict(q=law.exponent, sites=sites, **asdict(table)),
                separators=(",", ":"),
            )
        )
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
