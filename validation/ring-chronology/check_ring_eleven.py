"""Exclude an eleventh site for every exceptional ten at p = 19 and 31.

Input is the summary.json emitted by check_ring_prism_search.py. Completeness
of its two orbit lists is a prerequisite. The extra-site test uses only
standard-library integer arithmetic and is independent of the original search.
"""

import json
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

COORDS = range(4)
BASIS = tuple(tuple(int(i == j) for j in COORDS) for i in COORDS)


def require(ok, witness):
    if not ok:
        raise AssertionError(witness)


def permitted(p):
    # For the dependence (x_0,...,x_3,-1), a nonzero multiple r has
    # residue sum p iff the first four residues sum to r.
    result = set()
    for triple in product(range(p), repeat=3):
        x = (*triple, (1 - sum(triple)) % p)
        if all(sum(r * a % p for a in x) != r for r in range(1, p)):
            result.add(x)
    return result


def inverse(frame, p):
    """Rows of the frame are sites. Return inverse rows for right multiplication."""
    rows = [[*v, *unit] for v, unit in zip(frame, BASIS, strict=True)]
    for j in COORDS:
        pivot = next((i for i in range(j, 4) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = pow(rows[j][j], -1, p)
        rows[j] = [scale * x % p for x in rows[j]]
        for i in COORDS:
            if i != j:
                factor = rows[i][j]
                rows[i] = [
                    (x - factor * y) % p for x, y in zip(rows[i], rows[j], strict=True)
                ]
    return tuple(tuple(v[4:]) for v in rows)


def change(x, matrix, p):
    return tuple(sum(x[i] * matrix[i][j] for i in COORDS) % p for j in COORDS)


def exclude(p, extra, allowed):
    require(len(extra) == 6, extra)
    for v in extra:
        require(len(v) == 3 and all(type(x) is int and 0 <= x < p for x in v), v)
    sites = BASIS + tuple((*v, (1 - sum(v)) % p) for v in extra)
    require(len(set(sites)) == 10 and all(v in allowed for v in sites[4:]), sites)
    candidates = allowed.difference(sites)
    tested = 0
    for index, frame in enumerate(combinations(sites, 4), 1):
        if index == 1:
            continue  # The initial permitted set already uses this frame.
        inv = inverse(frame, p)
        if inv is None:
            continue  # Dependent fours are unnecessary for the exclusion.
        require(tuple(change(v, inv, p) for v in frame) == BASIS, frame)
        tested += 1
        candidates = {x for x in candidates if change(x, inv, p) in allowed}
        if not candidates:
            return {"last_combination": index, "additional_frames": tested}
    raise AssertionError(("possible eleventh site", p, sites, min(candidates)))


def main(path):
    data = json.loads(Path(path).read_text())["ten_orbits"]
    results = {}
    for p, expected in ((19, 27), (31, 1)):
        cases = data[str(p)]["canonical_extra_points"]
        require(len(cases) == expected, p)
        allowed = permitted(p)
        records = [exclude(p, extra, allowed) for extra in cases]
        results[p] = {
            "permitted_coordinates": len(allowed),
            "last_combinations": dict(Counter(r["last_combination"] for r in records)),
            "records": records,
            "extensions": 0,
        }
    return results


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_ring_eleven.py summary.json")
    print(json.dumps(main(sys.argv[1]), indent=2, sort_keys=True))
