"""Check the finite lowercase/absent relation against a complete sixteen-leaf census."""

import argparse
import csv
import gzip
from collections import Counter, defaultdict
from contextlib import nullcontext
from itertools import product
from pathlib import Path

from check_acyclic_nonmirror_fork import capped
from check_nested_twin_forks import term
from check_two_ring_alkene_hands import stock_row


def read_table(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as stream:
        table = {}
        for row in csv.DictReader(stream, delimiter="\t"):
            pair = row["left"], row["right"]
            assert pair not in table
            table[pair] = row["descriptor"]
    return table


def check(acyclic, ring, stock):
    words = tuple(f"{i:08b}" for i in range(256))
    assert set(acyclic) == set(ring) == set(product(words, repeat=2))
    digits = str.maketrans("01", "10")
    groups = defaultdict(set)
    coincidences = Counter()
    exceptions = Counter()
    for (u, v), letter in acyclic.items():
        assert letter in ("-", "r", "s", "R", "S")
        assert (letter == "-") == (u == v)
        structurally_related = u == v or u.translate(digits)[::-1] == v
        observed = letter in ("-", "r", "s")
        coincidences[structurally_related, observed] += 1
        if observed:
            groups[u].add(v)
        if not structurally_related and observed:
            exceptions[ring[u, v]] += 1
            left, right = (term(tuple(map(int, word))) for word in (u, v))
            mol, focus = capped((left, right, 0))
            stock_row(stock, f"nonmirror-{u}-{v}", mol, (focus,), letter)
    # The relation is an equivalence exactly if each member has the same neighbourhood.
    for u, block in groups.items():
        assert u in block and all(groups[v] == block for v in block)
    blocks = {tuple(sorted(block)) for block in groups.values()}
    sizes = Counter(map(len, blocks))
    assert sizes == {1: 16, 2: 108, 4: 6} and sum(exceptions.values()) == 48
    print("Acyclic letters", dict(sorted(Counter(acyclic.values()).items())))
    print(
        "Structural equality or mirror versus absent or lowercase", dict(coincidences)
    )
    print("Observed block sizes", dict(sorted(sizes.items())))
    print(
        "Ring descriptors on the 48 exceptional ordered pairs",
        dict(sorted(exceptions.items())),
    )
    for block in sorted(b for b in blocks if len(b) == 4):
        print("quartet", *block, sep="\t")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("acyclic", type=Path)
    parser.add_argument("ring", type=Path)
    parser.add_argument("--export-centres", type=Path)
    args = parser.parse_args()
    with (
        args.export_centres.open("w") if args.export_centres else nullcontext() as stock
    ):
        check(read_table(args.acyclic), read_table(args.ring), stock)
