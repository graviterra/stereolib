"""Independent checks of scalar support, dictionary rank and feedback."""

import json
import sys
from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import xor
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_dictionary_projection import example
from check_sparse_closure import rank, scalar, word
from dictionary_ring_closure import (
    NoCertificate,
    _pack,
    allocate,
    build,
    compile_table,
    decomposition,
    groups,
    witness,
)


def allocation_tests(rng):
    def check(m, errors):
        parts = allocate(m, errors)
        used = [j for part in parts for j in part]
        assert len(set(used)) == len(used) and len(parts) == m and all(parts)
        rows = [
            reduce(xor, (errors[j] for j in part), 1 << i)
            for i, part in enumerate(parts)
        ]
        assert rank(rows) == m

    cases = 0
    for m in range(4):
        for errors in product(range(1 << m), repeat=m + 1):
            check(m, errors)
            cases += 1
    for m in (4, 8, 16, 32, 64):
        for _ in range(20):
            check(m, [rng.getrandbits(m) for _ in range(m + 1)])
    assert allocate(1, [1, 1]) == [[0, 1]]
    return cases


def verify_plan(plan):
    labels = plan["labels"]
    pivots = plan["pivots"]
    gates = plan["gates"]
    assert plan["forced_Z"] == 0 and len(plan["radices"]) == len(labels) - len(pivots)
    assert all(plan["pairs"][i] == (1 << j, 0) for j, i in enumerate(pivots))
    used = {pivots[0]}
    flips = set(plan["flips"])
    # Work in the full space of pin values. This avoids computing the
    # error transfer matrix or replaying the compiler's row swaps.
    pins = {0: 0, **{1 << j: 1 << j for j in range(len(pivots))}}
    checks = []
    for z, args, block in gates:
        assert len(args) in (2, 3) and reduce(xor, args) == z and z not in pins
        assert block and used.isdisjoint(block) and len(block) == len(set(block))
        used.update(block)
        assert reduce(xor, (labels[i] for i in block)) == 0
        assert sum(i not in flips for i in block) % 2 == 1
        pins[z] = 1 << (len(pins) - 1)
        checks.append(reduce(xor, (pins[a] for a in args), pins[z]))
    sites = [pins[a] ^ pins[b] for a, b in plan["pairs"]]
    assert [a ^ b for a, b in plan["pairs"]] == list(labels)
    augmented = [
        c ^ reduce(xor, (sites[i] for i in block))
        for c, (_, _, block) in zip(checks, gates, strict=True)
    ]
    assert rank(augmented) == rank(augmented + checks) == len(gates)
    return augmented


def zero(coefficients, signs):
    return (
        sum(a * s + b * t for (a, b), (s, t) in zip(coefficients, signs, strict=True))
        == 0
    )


def check_lift(plan, w):
    signs = witness(plan, w)
    assert all(abs(s) == abs(t) == 1 for s, t in signs)
    assert "".join("ZE"[s != t] for s, t in signs) == w
    assert zero(plan["coefficients"], signs)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("invalid request accepted")


def negative_control():
    labels, table = example()
    plan = compile_table(table)
    final = verify_plan(plan)
    for u in range(256):
        check_lift(plan, word(labels, 0, u))
    blocks = groups(labels, 31, 7)
    gates = [
        (z, args, block)
        for (z, args, _), block in zip(plan["gates"], blocks[:6], strict=True)
    ]
    assert [block for _, _, block in plan["gates"]] == [
        blocks[i] for i in (3, 1, 2, 0, 4, 5)
    ]
    # With the original order the last row repeats the fourth. Here is
    # an actual erroneous lift, with all inputs zero and gate errors 2,4,6.
    pins = {0: 0, **{1 << i: 0 for i in range(8)}}
    pins.update({z: j % 2 for j, (z, _, _) in enumerate(gates)})
    flips = {block[0] for _, _, block in gates}
    pairs = plan["pairs"]
    w = "".join("ZE"[pins[x] ^ pins[y]] for x, y in pairs)
    assert w == "ZEZZEZZEZZEZEEEEZZZZEEEEZZZZZZZZ"
    assert w not in {word(labels, 0, u) for u in range(256)}
    reject(witness, plan, w)
    d = [
        pins[x] + pins[y] - 1 if j in flips else pins[x] - pins[y]
        for j, (x, y) in enumerate(pairs)
    ]
    s = [x or 1 for x in d]
    for z, args, block in gates:
        free = [i for i in block if not d[i]]
        target = sum(pins[a] for a in args) - 1 - pins[z]
        for j in free[: (len(free) - target) // 2]:
            s[j] = -1
    signs = [(a, a if c == "Z" else -a) for a, c in zip(s, w, strict=True)]
    bad, _ = _pack(32, 31, plan["pivots"], pairs, gates, flips, 0)
    assert zero(bad, signs) and not zero(plan["coefficients"], signs)

    def rowset(g):
        basis = {0: 0, **{1 << i: 1 << i for i in range(8)}}
        basis.update({z: 256 << i for i, (z, _, _) in enumerate(g)})
        return [
            reduce(
                xor,
                (basis[x] for j in group for x in pairs[j]),
                reduce(xor, (basis[x] for x in args), basis[z]),
            )
            for z, args, group in g
        ]

    rows = rowset(gates)
    assert rowset(plan["gates"]) == final
    assert [x >> 8 for x in rows] == [1, 10, 4, 56, 16, 56]
    assert rank(rows) == 5
    return {
        "rejected": w,
        "before": [x >> 8 for x in rows],
        "after": [x >> 8 for x in final],
        "bad_lift": signs,
    }


def run():
    rng = Random(641125)
    exhaustive = allocation_tests(rng)
    counts = Counter()
    signed = 0
    for n in range(2, 10):
        for _ in range(32):
            k = rng.randint(1, n)
            labels = [1 << i for i in range(k)] + [
                rng.randrange(1 << k) for _ in range(n - k)
            ]
            rng.shuffle(labels)
            offset = rng.randrange(1 << n)
            try:
                plan = build(labels, k, offset, batch=rng.choice((None, 2, 3, 7)))
            except NoCertificate:
                counts["declined"] += 1
                continue
            verify_plan(plan)
            expected = {word(labels, offset, u) for u in range(1 << k)}
            assert scalar(plan) == expected
            for w in expected:
                check_lift(plan, w)
            counts["success"] += 1
            signed += 4**n
            counts["with_gates"] += int(bool(plan["gates"]))
    assert counts["with_gates"] > 0
    # High-rank graph and arbitrary column sets, including repeated labels.
    graph = [1 << i for i in range(20)] + [
        (1 << i) | (1 << j) for i, j in combinations(range(20), 2)
    ]
    plan = build(graph, 20)
    assert not plan["gates"]
    verify_plan(plan)
    for _ in range(100):
        check_lift(plan, word(graph, 0, rng.getrandbits(20)))
    large = []
    for k, n, batch in [(7, 80, None), (9, 220, None), (11, 500, None), (12, 800, 8)]:
        labels = [1 << i for i in range(k)]
        labels += rng.sample([i for i in range(1 << k) if i not in labels], n - k)
        offset = rng.getrandbits(n)
        plan = build(labels, k, offset, batch=batch)
        verify_plan(plan)
        for _ in range(100):
            check_lift(plan, word(labels, offset, rng.getrandbits(k)))
        large.append([k, n, plan["method"], len(plan["gates"])])
    for k in range(1, 12):
        for b in range(2, 8):
            labels = list(range(1 << k))
            pairs = decomposition(labels, k, b)
            assert pairs == decomposition(iter(labels), k, b)
            assert [x ^ y for x, y in pairs] == labels
            r = k * b // (2 * b - 1)
            assert len({x for pair in pairs for x in pair}) <= len(labels) / b + 2 ** (
                k - r
            ) + b * 2 ** (r - r // b)
    reject(allocate, 1, [1])
    reject(build, [1, 1, 3], 2)
    reject(build, [1, -1], 1)
    reject(build, [1, 0], 1, 4)
    reject(compile_table, {"offset": "00", "generators": ["00"]})
    reject(compile_table, {"offset": "10", "generators": ["1x"]})
    return {
        "allocation_cases": exhaustive,
        "small": counts,
        "sign_patterns": signed,
        "large": large,
        "control": negative_control(),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps(run(), indent=2))
