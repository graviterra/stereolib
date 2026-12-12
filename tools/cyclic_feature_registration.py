"""Find every shared registration of two fully annotated cycles.

Input JSON maps each named feature to [left, right], two nonempty strings
of equal common length. Each character is an exact site value. A returned
shift t, with sign s, maps left site i to right site s*i+t modulo the length.
Each orientation lists all shifts as one residue class, or gives the names
of at most two features whose shifts already conflict. If both orientations
fail, conflict lists a set of features that becomes consistent on deleting
any one member.
"""
import argparse
import json
from math import gcd
from pathlib import Path


def _combine(a, m, b, p):
    """Intersect two congruences, returning their residue and period."""
    g = gcd(m, p)
    if (b - a) % g:
        return None
    modulus = p // g
    step = ((b - a) // g * pow(m // g, -1, modulus)) % modulus
    return (a + m * step) % (m * modulus), m * modulus


def _orientation(layers, periods, sign):
    residue, period = 0, 1
    previous = []
    for name, (left, right) in layers.items():
        oriented = right if sign == 1 else right[:1] + right[:0:-1]
        first = (oriented + oriented[:-1]).find(left)
        if first < 0:
            return {"sign": sign, "conflict": [name]}
        p = periods[name]
        b = sign * first % p
        merged = _combine(residue, period, b, p)
        if merged is None:
            # Generalized CRT guarantees a conflicting original pair.
            for earlier, a, m in previous:
                if (a - b) % gcd(m, p):
                    return {"sign": sign, "conflict": [earlier, name]}
            raise AssertionError("Inconsistent congruences have no conflicting pair")
        previous.append((name, b, p))
        residue, period = merged
    return {"sign": sign, "residue": residue, "period": period}


def compare_layers(layers):
    """Compare scalar feature strings on a cycle permitting both traversals."""
    if not isinstance(layers, dict) or not layers:
        raise ValueError("Supply at least one named feature")
    periods = {}
    n = None
    for name, pair in layers.items():
        if (not isinstance(name, str) or not name or not isinstance(pair, (list, tuple))
                or len(pair) != 2 or not all(isinstance(x, str) and x for x in pair)):
            raise ValueError("Each feature needs a name and two nonempty strings")
        left, right = pair
        if n is None:
            n = len(left)
        if len(left) != n or len(right) != n:
            raise ValueError("All feature strings must have the same cycle length")
        # The first positive rotation fixing a word generates its periods.
        periods[name] = (left + left).find(left, 1)
    orientations = [_orientation(layers, periods, s) for s in (1, -1)]
    result = {"sites": n, "orientations": orientations,
              "equivalent": any("residue" in row for row in orientations)}
    if not result["equivalent"]:
        keys = list(dict.fromkeys(name for row in orientations for name in row["conflict"]))
        for name in tuple(keys):
            remaining = {k: layers[k] for k in keys if k != name}
            if all("conflict" in _orientation(remaining, periods, s) for s in (1, -1)):
                keys.remove(name)
        result["conflict"] = keys
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("features", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(compare_layers(json.loads(args.features.read_text())), indent=2))
    except (OSError, ValueError) as exc:
        parser.exit(2, f"{exc}\n")
