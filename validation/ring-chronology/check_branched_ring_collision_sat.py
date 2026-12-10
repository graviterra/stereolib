"""Compare the symbolic double-forward circuit with direct molecular orbit enumeration."""

import sys
from itertools import product
from pathlib import Path
from subprocess import CompletedProcess, TimeoutExpired
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from branched_ring_collision_sat import decide
from heterocycle_ring_recovery import _sites, assignments


def brute(sites):
    zs, pairs = _sites(sites)
    n = len(zs)
    active = [i for i, p in enumerate(pairs) if p and p[0] != p[1]]
    # Normalize supplied pendant order before independently constructing molecular orbits.
    swap = {i: pairs[i][0] < pairs[i][1] for i in active}
    colour = [(z, tuple(sorted(p))) for z, p in zip(zs, pairs)]
    motions = [
        (k, e)
        for k, e in product(range(n), (-1, 1))
        if all(c == colour[(k + e * i) % n] for i, c in enumerate(colour))
    ]
    seen = {}
    for bits in product((False, True), repeat=len(active)):
        h = [None] * n
        for i, b in zip(active, bits):
            h[i] = b
        d = tuple(r.descriptor for r in assignments(sites, h))
        normal = {i: h[i] ^ swap[i] for i in active}
        key = min(
            tuple(normal[(k + e * i) % n] ^ (e < 0) for i in active) for k, e in motions
        )
        if key != seen.setdefault(d, key):
            return True
    return False


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    checked = 0
    for n in (3, 4):
        for sites in product((8, (17, 1), (1, 17), (1, 1)), repeat=n):
            result = decide(sites, timeout=10)
            assert result.status == ("SAT" if brute(sites) else "UNSAT"), (
                sites,
                result,
            )
            checked += 1
    tree = 1
    for _ in range(7):
        tree = (1, tree, tree)
    for sites, expected in (
        ([(1, 17)] * 9, "SAT"),
        ([(1, tree)] * 9, "UNSAT"),
        ([(1, 17), 16, (17, 1), 8] * 2, None),
    ):
        result = decide(sites, timeout=30)
        assert result.status == (expected or ("SAT" if brute(sites) else "UNSAT")), (
            result
        )
        if result.status == "SAT":
            assert result.witnesses and result.descriptors
    for code, out in [
        (20, ""),
        (0, "s UNSATISFIABLE"),
        (10, "s SATISFIABLE\nv 0"),
        (20, "s UNSATISFIABLE\ns UNKNOWN"),
    ]:
        with patch(
            "branched_ring_collision_sat.subprocess.run",
            return_value=CompletedProcess([], code, out, ""),
        ):
            assert decide([(17, 1)] * 3, solver="mock").status == "UNKNOWN"
    with patch(
        "branched_ring_collision_sat.subprocess.run",
        side_effect=TimeoutExpired("mock", 1),
    ):
        assert decide([(17, 1)] * 3, solver="mock").status == "UNKNOWN"
    print(
        f"{checked} exhaustive small constitutions, nine-site shallow/deep controls, mixed O/S and solver failure cases passed."
    )


if __name__ == "__main__":
    main()
