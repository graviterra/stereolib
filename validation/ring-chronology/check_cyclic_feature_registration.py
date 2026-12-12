"""Check compressed cyclic registrations and their conflict certificates by direct enumeration."""
import json
import sys
from itertools import combinations, product
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from cyclic_feature_registration import compare_layers


def brute(layers, sign, n):
    return {t for t in range(n) if all(
        all(x == right[(sign * i + t) % n] for i, x in enumerate(left))
        for left, right in layers.values())}


def verify(layers):
    result = compare_layers(layers)
    n = result["sites"]
    expected = {}
    for row in result["orientations"]:
        s = row["sign"]
        expected[s] = brute(layers, s, n)
        if "conflict" in row:
            keys = row["conflict"]
            assert 1 <= len(keys) <= 2
            assert not brute({k: layers[k] for k in keys}, s, n)
            assert not expected[s]
        else:
            assert n % row["period"] == 0
            assert set(range(row["residue"], n, row["period"])) == expected[s]
    assert result["equivalent"] == bool(expected[1] | expected[-1])
    if not result["equivalent"]:
        keys = result["conflict"]
        assert 1 <= len(keys) <= 4
        assert all(not brute({k: layers[k] for k in keys}, s, n) for s in (1, -1))
        for dropped in keys:
            remaining = {k: layers[k] for k in keys if k != dropped}
            assert any(brute(remaining, s, n) for s in (1, -1))
    return result


def main():
    # Include coincident signs on one or two sites, primitive and periodic
    # words, jointly shifted records, and mutually inconsistent transitions.
    total = 0
    for n in range(1, 5):
        strings = tuple(map("".join, product("01", repeat=n)))
        for left, right in product(strings, repeat=2):
            verify({"one": (left, right)})
            total += 1
    rng = Random(731)
    for n in (5, 6, 8, 12, 15, 24, 30, 60):
        divisors = [d for d in range(1, n + 1) if n % d == 0]
        for trial in range(100):
            layers = {}
            s, t = rng.choice((-1, 1)), rng.randrange(n)
            for j in range(rng.randint(2, 9)):
                p = rng.choice(divisors)
                left = "".join(rng.choices("ACG", k=p)) * (n // p)
                if trial % 2:
                    s, t = rng.choice((-1, 1)), rng.randrange(n)
                right = "".join(left[s*(i-t) % n] for i in range(n))
                layers[str(j)] = (left, right)
            verify(layers)
            total += 1
    example = ROOT / "docs/papers/data/tetraene-registration/four-channel/features.json"
    layers = json.loads(example.read_text())
    assert set(verify(layers)["conflict"]) == set("ABCD")
    for keys in combinations(layers, 3):
        assert verify({k: layers[k] for k in keys})["equivalent"]
    # An unknown site is a different matching semantics. If site t is the
    # image of the unique E, the local reading "site j is Z" means t != j.
    for n in (3, 4, 5, 12, 29):
        positions = set(range(n))
        allowed = [positions - {j} for j in range(n)]
        assert not set.intersection(*allowed)
        for j in range(n):
            assert set.intersection(*(a for i, a in enumerate(allowed) if i != j)) == {j}
    print(f"{total} comparisons agree with all direct site maps and conflict certificates.")
    print("C48 needs all four complete features. One-site exclusions can need every site.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable validation assertions.")
    main()
