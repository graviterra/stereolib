"""Find a minimum-degree invariant with odd integer values that negates in a mirror.

Use the sites and signed one-based generators of site_action.py. At most
eight binary sites are allowed. A mirror reverses CH, TC, TB and OH, and
fixes DB. A word lists signs in input order. Coefficients are rational
strings on square-free monomials indexed by one-based site numbers.

The calculation exhausts sign words and expands the group. It concerns
the supplied action, without inferring any chemical realizability.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm, prod
from pathlib import Path

from site_action import Action


def primitive(row):
    divisor = gcd(*row)
    return [x // divisor for x in row] if divisor else []


def odd_kernel(rows, width):
    """Solve a homogeneous integer system with every coordinate odd.

    Reduce by earlier pivots, then divide out the entire row gcd before
    testing parity. A primitive row has an odd pivot. Back substitution
    therefore works over fractions with odd denominators.
    """
    pivots = []
    for raw in rows:
        row = primitive(raw)
        for j, pivot in pivots:
            if not row:
                break
            if row[j]:
                a, b = pivot[j], row[j]
                row = primitive(
                    [a * x - b * y for x, y in zip(row, pivot, strict=True)]
                )
        if not row:
            continue
        if sum(row) % 2:
            return None
        j = next(i for i, x in enumerate(row) if x % 2)
        pivots.append((j, row))

    z = [Fraction(1)] * width
    for j, row in reversed(pivots):
        z[j] = -sum(x * z[i] for i, x in enumerate(row) if i != j) / row[j]
    scale = lcm(*(x.denominator for x in z))
    return [int(scale * x) for x in z]


def image(word, element):
    """Carry each sign to its destination with the indicated inversion."""
    result = [0] * len(word)
    for x, j in zip(word, element, strict=True):
        result[abs(j) - 1] = x if j > 0 else -x
    return tuple(result)


def signs(word):
    return "".join("+" if x == 1 else "-" for x in word)


def paired_orbits(group):
    """Keep one orbit per mirror pair, or exhibit a map to the mirror."""
    seen = set()
    orbits = []
    for word in product((1, -1), repeat=len(group.sites)):
        if word in seen:
            continue
        mirror = tuple(
            x if kind == "DB" else -x for x, kind in zip(word, group.sites, strict=True)
        )
        orbit = {image(word, g) for g in group.rows}
        if mirror in orbit:
            g = next(g for g in group.rows if image(word, g) == mirror)
            return [], {"word": signs(word), "element": list(g)}
        orbits.append((word, orbit))
        seen.update(orbit)
        seen.update(image(mirror, g) for g in group.rows)
    return orbits, None


def walsh_rows(group, orbits):
    """Nonzero mirror-odd character sums over representative orbits.

    Mirror partners double each contribution. Mirror-even sums vanish
    identically after weighting the partners with opposite values.
    """
    n = len(group.sites)
    for degree in range(1, n + 1):
        for support in combinations(range(n), degree):
            if sum(group.sites[i] != "DB" for i in support) % 2:
                row = [
                    sum(prod(w[i] for i in support) for w in orbit)
                    for _, orbit in orbits
                ]
                if any(row):
                    yield support, row


def solve(problem, limit=256):
    """Report degree thresholds, using null for an impossible requirement.

    maximum_first_order is the maximum, over all words, of the first
    marginal order distinguishing the word from its mirror. A single
    mirror-equivalent word makes this maximum infinite (reported as null).
    single_orbit_degree permits a common rational rescaling of one signed
    monomial orbit. unit_orbit_degree requires all coefficients to be ±1.
    """
    sites = problem.get("sites") if isinstance(problem, dict) else None
    if isinstance(sites, list) and (len(sites) > 8 or "SP" in sites):
        raise ValueError("expected at most eight signed sites, excluding SP")
    group = Action(problem, limit)
    orbits, obstruction = paired_orbits(group)
    result = {
        "order": len(group.rows),
        "mirror_obstruction": obstruction,
        "maximum_first_order": None,
        "odd_degree": None,
        "single_orbit_degree": None,
        "unit_orbit_degree": None,
        "orbit_values": [],
        "coefficients": [],
    }
    if obstruction:
        return result

    rows = list(walsh_rows(group, orbits))
    # A nonzero row witnesses survival. An odd number of distinct
    # supports then gives an odd sum of signed monomials on every word.
    for support, row in rows:
        images = {frozenset(abs(g[i]) for i in support) for g in group.rows}
        # Rescale each sum over a configuration orbit to the sum over
        # distinct supports. Test for equal 2-adic valuations via the gcd.
        values = [
            x * len(images) // len(orbit)
            for x, (_, orbit) in zip(row, orbits, strict=True)
        ]
        scale = gcd(*values)
        if result["single_orbit_degree"] is None and all(
            x // scale % 2 for x in values
        ):
            result["single_orbit_degree"] = len(support)
        if len(images) % 2:
            result["unit_orbit_degree"] = len(support)
            break
    first = max(
        next(len(support) for support, row in rows if row[j])
        for j in range(len(orbits))
    )
    result["maximum_first_order"] = first
    n = len(group.sites)
    for degree in range(first, n + 1):
        constraints = (row for support, row in rows if len(support) > degree)
        z = odd_kernel(constraints, len(orbits))
        if z is not None:
            break
    else:
        raise ArithmeticError("no solution at full degree")
    result["odd_degree"] = degree
    result["orbit_values"] = [
        {"word": signs(word), "value": value}
        for (word, _), value in zip(orbits, z, strict=True)
    ]
    for support, row in rows:
        total = sum(x * y for x, y in zip(row, z, strict=True))
        if total:
            result["coefficients"].append(
                {
                    "sites": [i + 1 for i in support],
                    "coefficient": str(Fraction(2 * total, 2**n)),
                }
            )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("--limit", type=int, default=256)
    args = parser.parse_args()
    try:
        data = json.loads(args.problem.read_text(encoding="utf-8"))
        print(json.dumps(solve(data, args.limit), indent=2))
    except (ValueError, TypeError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
