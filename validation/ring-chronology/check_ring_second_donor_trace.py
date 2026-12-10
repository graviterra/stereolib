"""Check the cyclic recurrence against rooted CIP decisions and saved 48-site hands."""

import argparse
import csv
import sys
from collections import defaultdict
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from halocycloalkane_priority import assignments
from heterocycle_ring_recovery import _pendant_key
from heterocycle_ring_recovery import assignments as branched
from ring_second_donor_trace import decode, encode, seed_length


def trace_of(rows, active, n):
    return "".join(
        str(
            int(
                rows[i].rule == "4b"
                and rows[i].distance == (active[(j + 2) % len(active)] - i) % n
            )
        )
        for j, i in enumerate(active)
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--panel", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output and not args.panel:
        parser.error("--output requires --panel")
    count = 0
    for n in range(5, 14):
        fibres = defaultdict(set)
        for b in product("01", repeat=n):
            word = "".join(b)
            t = encode(word)
            rows = assignments([17] * n, [s == "1" for s in b])
            assert trace_of(rows, list(range(n)), n) == t
            fibres[t].add(word)
            count += 1
        for b in product("01", repeat=n):
            t = "".join(b)
            actual = decode(t)
            assert set(actual) == fibres.get(t, set())
            if actual:
                k = seed_length(n)
                assert len(actual) == len({w[:k] for w in actual}) == 2**k
                assert decode(t, prefix=actual[-1][:k]) == (actual[-1],)
    rng = Random(197809)
    for n in (15, 16, 24, 47, 48, 95, 96, 257, 1024):
        w = "".join(rng.choices("01", k=n))
        assert decode(encode(w), prefix=w[: seed_length(n)]) == (w,)
    # Different pendant orderings at symmetry-related sites. Work in a
    # canonical pendant frame before testing the parity formula.
    tree = 1
    for _ in range(7):
        tree = (1, tree, tree)
    sets = [
        [(1, tree)] * 9,
        [(17, 1), 8, (1, 17), 8] * 3,
        [(9, (1, 1, 1)), 16, ((9, 9, 9), 1), 16] * 4,
    ]
    for sites in sets:
        active = [j for j, p in enumerate(sites) if isinstance(p, tuple)]
        for _ in range(8):
            w = "".join(rng.choices("01", k=len(active)))
            h = [None] * len(sites)
            for i, b in zip(active, w, strict=True):
                a, z = sites[i]
                h[i] = (b == "1") ^ (_pendant_key(a) < _pendant_key(z))
            rows = branched(sites, h)
            assert trace_of(rows, active, len(sites)) == encode(w)
    print(
        f"{count} uniform inputs, all candidate traces through size 13, branched C/O/S controls and lengths through 1024 passed."
    )
    if args.panel:
        proofs = []
        seen = set()
        with args.panel.open() as f:
            for row in csv.DictReader(f, delimiter="\t"):
                w = row["hand_at_locants_1_to_48"]
                rows = assignments([17] * 48, [s == "1" for s in w])
                t = trace_of(rows, list(range(48)), 48)
                assert t == encode(w) and t not in seen and len(decode(t)) == 16
                seen.add(t)
                proofs.append((row["id"], w, t))
        assert len(proofs) == 1287
        if args.output:
            with args.output.open("w") as f:
                wr = csv.writer(f, delimiter="\t", lineterminator="\n")
                wr.writerow(("original_id", "indexed_hands", "second_donor_flags"))
                wr.writerows(proofs)
        print("All 1,287 saved C48 configurations have distinct second-donor flags.")


if __name__ == "__main__":
    main()
