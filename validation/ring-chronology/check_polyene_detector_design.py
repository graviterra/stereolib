"""Check positive-rise detector menus on the balanced two-shoulder-per-alkene model.

A report answers whether a given registered E/Z word occurs in one walk
satisfying every requested rise. The empty conjunction is allowed. Counts
of distinguishable subensembles include the empty subensemble.
"""

import argparse
import csv
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from random import Random

WORDS = ("ZZZ", "EEZ", "EZE", "ZEE")


def subsets(mask: int):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def balanced_walks(n: int) -> dict[str, list[int]]:
    """Group the actual walks by the word read from the two steps at each site."""
    walks = defaultdict(list)
    for rises in combinations(range(2 * n), n):
        mask = sum(1 << j for j in rises)
        word = "".join(
            "E" if (mask >> (2 * j)) & 3 in (0, 3) else "Z" for j in range(n)
        )
        walks[word].append(mask)
    assert len(walks) == (2 ** (n - 1) if n else 1)
    assert all(w.count("E") % 2 == 0 for w in walks)
    return walks


@dataclass(frozen=True)
class Factors:
    e: tuple[int, ...]  # one or two measured endpoints of each hit E axis
    single: tuple[int, ...]  # endpoint masks of singly measured Z axes
    double: tuple[int, ...]  # both endpoints of doubly measured Z axes
    low: int
    high: int

    @classmethod
    def for_word(cls, word: str, menu: int) -> "Factors":
        k = word.count("E")
        if k % 2:
            raise ValueError("An odd-E word has no balanced walk.")
        hit_e, single, double = [], [], []
        for i, letter in enumerate(word):
            block = menu & (3 << (2 * i))
            if block:
                if letter == "E":
                    hit_e.append(block)
                elif block.bit_count() == 1:
                    single.append(block)
                else:
                    double.append(block)
        t = len(hit_e)
        # The k E axes must have exactly k/2 rising pairs. The k-t
        # unmeasured pairs can supply any remaining count from 0 to k-t.
        return cls(
            tuple(hit_e),
            tuple(single),
            tuple(double),
            max(0, k // 2 - (k - t)),
            min(t, k // 2),
        )

    def product_elements(self):
        for copy, single, equal in product(
            range(1 << len(self.double)),
            range(1 << len(self.single)),
            range(1 << len(self.e)),
        ):
            if self.low <= equal.bit_count() <= self.high:
                yield copy, single, equal

    def signature(self, point: tuple[int, int, int]) -> int:
        copy, single, equal = point
        # Each doubly hit Z pair has exactly one rise. Opposite choices
        # therefore generate incomparable components, indexed by copy.
        sig = sum(
            (block & -block) << ((copy >> j) & 1) for j, block in enumerate(self.double)
        )
        sig |= sum(block for j, block in enumerate(self.single) if single & (1 << j))
        return sig | sum(block for j, block in enumerate(self.e) if equal & (1 << j))

    def minimum(self) -> int:
        return (1 << len(self.double)) * comb(len(self.e), self.high)


def below(left: tuple[int, int, int], right: tuple[int, int, int]) -> bool:
    return (
        left[0] == right[0]
        and left[1] & right[1] == left[1]
        and left[2] & right[2] == left[2]
    )


def check_order(word: str, menu: int, masks: list[int]) -> Factors:
    factors = Factors.for_word(word, menu)
    points = list(factors.product_elements())
    images = [factors.signature(point) for point in points]
    actual = {m & menu for m in masks}
    assert len(points) == len(actual) and set(images) == actual
    maximal = 0
    for i, a in enumerate(images):
        has_larger = False
        for j, b in enumerate(images):
            assert (a & b == a) == below(points[i], points[j])
            if a != b and a & b == a:
                has_larger = True
        maximal += not has_larger
    assert maximal == factors.minimum()
    return factors


def count_ideals(factors: Factors) -> int:
    """Enumerate downward-closed subsets of just one component, then combine copies."""
    component = [p for p in factors.product_elements() if p[0] == 0]
    predecessors = [
        sum(1 << j for j, b in enumerate(component) if below(b, a)) for a in component
    ]
    count = sum(
        all(
            not (mask & (1 << i)) or mask & pre == pre
            for i, pre in enumerate(predecessors)
        )
        for mask in range(1 << len(component))
    )
    return count ** (1 << len(factors.double))


def count_archives(menu: int, walks: list[int]) -> int:
    """Independently enumerate every subset of these real poses and its complete answer vector."""
    answers = set()
    for subset in subsets((1 << len(walks)) - 1):
        report = 0
        for q in subsets(menu):
            if any(subset & (1 << i) and walk & q == q for i, walk in enumerate(walks)):
                report |= 1 << q
        answers.add(report)
    return len(answers)


def triene_table() -> list[tuple]:
    walks = balanced_walks(3)
    rows = []
    for menu in range(64):
        minima, counts = [], []
        for word in WORDS:
            factors = check_order(word, menu, walks[word])
            ideals = count_ideals(factors)
            assert ideals == count_archives(menu, walks[word])
            minima.append(factors.minimum())
            counts.append(ideals)
        shoulders = ",".join(str(j + 1) for j in range(6) if menu & (1 << j)) or "none"
        rows.append((menu, shoulders, sum(minima), *minima, prod(counts), *counts))
    assert rows[0][7] == 16 and rows[63][7] == 2**20
    for row in rows:
        menu = row[0]
        if menu.bit_count() == 3:
            once_per_axis = all(((menu >> i) & 3).bit_count() == 1 for i in (0, 2, 4))
            assert row[2] == 7 and row[7] == (14580 if once_per_axis else 1944)
    return rows


def general_controls() -> int:
    checked = 0
    rng = Random(290671)
    for n in (0, 1, 2, 4, 5, 6, 7):
        walks = balanced_walks(n)
        full = (1 << (2 * n)) - 1
        if n <= 4:
            menus = range(full + 1)
        else:
            menus = {
                0,
                full,
                1,
                3,
                sum(1 << (2 * j) for j in range(n)),
                *(rng.randrange(full + 1) for _ in range(12)),
            }
        for menu in menus:
            for word, masks in walks.items():
                check_order(word, menu, masks)
                checked += 1
    return checked


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", type=Path, metavar="DIR", help="save the 64 triene menu rows as TSV"
    )
    args = parser.parse_args()
    rows = triene_table()
    checked = general_controls()
    if args.write:
        args.write.mkdir(parents=True, exist_ok=True)
        with (args.write / "detector-design.tsv").open(
            "w", encoding="utf-8", newline=""
        ) as stream:
            tsv = csv.writer(stream, delimiter="\t", lineterminator="\n")
            tsv.writerow(
                (
                    "menu_mask",
                    "available_rising_shoulders",
                    "minimum_full_witnesses",
                    *(f"minimum_{w}" for w in WORDS),
                    "distinguishable_subensembles",
                    *(f"downsets_{w}" for w in WORDS),
                )
            )
            tsv.writerows(rows)
    print(
        f"64 triene menus, 256 per-word ideal counts verified against all pose subsets. "
        f"{checked} further word/menu posets checked against actual balanced walks through seven sites."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
