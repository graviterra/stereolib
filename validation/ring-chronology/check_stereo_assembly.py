"""Check exact indexed supports and compare all three-site optima independently."""

import json
import subprocess
import sys
from itertools import product
from pathlib import Path

TOOLS = Path(__file__).resolve().parents[2] / "tools"
sys.path.insert(0, str(TOOLS))
from stereo_assembly import solve


def check(words, expected):
    flanks = solve(words)
    assert len(flanks) == 2 * len(words[0])
    sizes = {}
    for key, states in flanks:
        assert isinstance(states, tuple) and set(states) <= {0, 1}
        if key is None:
            assert len(states) == 1
        else:
            assert set(states) == {0, 1}
            assert sizes.setdefault(key, len(states)) == len(states)
    assert set(sizes) == set(range(len(sizes)))
    assert max(sizes.values(), default=1) == expected
    observed = set()
    for setting in product(*(range(sizes[i]) for i in range(len(sizes)))):
        bits = [states[0 if key is None else setting[key]] for key, states in flanks]
        observed.add("".join("Z" if a == b else "E" for a, b in zip(bits[::2], bits[1::2])))
    assert observed == set(words)


def triene_oracle():
    """Fill six flank slots in any order, allowing redundant and repeated factors."""
    factors = []
    for mask in range(1, 128):
        choices = [0] + [j for j in range(1, 8) if mask & (1 << (j - 1))]
        cost = tuple(int(any(x & (1 << i) for x in choices)) for i in range(3))
        factors.append((choices, cost))
    # Keep the least maximum arity for each (slot counts, reachable words).
    layers = [{} for _ in range(7)]
    layers[0][((0, 0, 0), frozenset([0]))] = 1
    best = {}
    for layer in layers:
        for (slots, words), arity in layer.items():
            best[words] = min(best.get(words, 8), arity)
            for choices, cost in factors:
                counts = tuple(x + y for x, y in zip(slots, cost))
                if max(counts) > 2:
                    continue
                dest = layers[sum(counts)]
                key = counts, frozenset(x ^ y for x in words for y in choices)
                dest[key] = min(dest.get(key, 8), max(arity, len(choices)))
    return best


def main():
    for invalid in ([], [""], ["e"], ["EZ", "Z"], ["ZE?"], [1], "EZ", None):
        try:
            solve(invalid)
        except (ValueError, TypeError):
            continue
        raise AssertionError(invalid)

    check(["EZZE", "EZZE"], 1)
    check(["EZZE", "EEZE", "EZZZ"], 3)
    for parity in (0, 1):
        check(["".join(w) for w in product("ZE", repeat=3) if w.count("E") % 2 == parity], 2)

    best = triene_oracle()
    assert len(best) == 128
    for mask in range(1, 256):
        indices = [i for i in range(8) if mask & (1 << i)]
        words = ["".join("ZE"[(i >> j) & 1] for j in range(3)) for i in indices]
        check(words, best[frozenset(i ^ indices[0] for i in indices)])

    simplex = ["".join("ZE"[(t & i).bit_count() % 2] for i in range(1, 8)) for t in range(8)]
    check(simplex, 4)
    check(["Z" * 7] + ["Z" * i + "E" + "Z" * (6 - i) for i in range(7)], 8)
    grid = [
        "".join("ZE"[(x & i).bit_count() % 2] for x in (t, u, t ^ u) for i in (1, 2, 3))
        for t, u in product(range(4), repeat=2)
    ]
    check(grid, 3)
    output = subprocess.check_output([sys.executable, TOOLS / "stereo_assembly.py", *grid])
    assert json.loads(output) == {"arity": 3, "flanks": json.loads(json.dumps(solve(grid)))}
    print("All 255 nonempty triene supports matched the independent minima.")
    print("Verified simplex, zero-or-one E and grid supports at minimum arities 4, 8 and 3.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
