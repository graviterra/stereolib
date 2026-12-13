"""Route an ordered carbon skeleton on the diamond lattice. Standard Python.

Input JSON has "ports" (ordered lists of zero-based neighbours) and "word"
(one 0 or 1 per degree-3 or degree-4 frame, '-' elsewhere). Bit 0 means a
positive determinant of the first three ligands relative to the fourth,
using implicit H last. These are indexed frames, including symmetric ones.

A diamond-route-v1 record includes the input, the common number of bonds
"length", sum-zero Z^4 "hubs", and "edges" [u,v,runs]. A run [i,j,k] means
repeat (+e_i,-e_j) k times, starting at hub u for the first run. Every
visited vertex is carbon. For the tetrahedral vectors D in diamond_cycle.STEPS
write F(p) = sum_i p_i D_i. C at p has position 154 F(p)/(100 sqrt(3)) Å.
Every absent lattice neighbour q adds H at (45 F(p)+109 F(q))/(100 sqrt(3)).
This is an exact static geometry with prescribed bond lengths.
"""

import argparse
import json
from itertools import pairwise
from pathlib import Path

from diamond_cycle import STEPS, orientation
from exact_cover import read_json


def _check(ok, message):
    if not ok:
        raise ValueError(message)


def _integers(row, size):
    return (
        isinstance(row, (list, tuple))
        and len(row) == size
        and all(type(j) is int for j in row)
    )


def _skeleton(ports, word):
    _check(
        isinstance(ports, (list, tuple)) and len(ports) >= 2, "need at least two hubs"
    )
    n = len(ports)
    _check(isinstance(word, str) and len(word) == n, "need one character per hub")
    for i, row in enumerate(ports):
        _check(
            isinstance(row, (list, tuple))
            and 1 <= len(row) <= 4
            and _integers(row, len(row))
            and len(set(row)) == len(row)
            and i not in row
            and all(0 <= j < n for j in row),
            "expected simple graph of degrees 1 through 4",
        )
        _check(word[i] in ("01" if len(row) >= 3 else "-"), "invalid frame sign")
    _check(
        all(i in ports[j] for i, row in enumerate(ports) for j in row),
        "asymmetric edge",
    )
    seen = {0}
    todo = [0]
    while todo:
        for j in ports[todo.pop()]:
            if j not in seen:
                seen.add(j)
                todo.append(j)
    _check(len(seen) == n, "disconnected graph")
    return sorted((i, j) for i, row in enumerate(ports) for j in row if i < j)


def uniform_length(n, m):
    """Sufficient even bond count for every edge, ordering and sign word."""
    return 48 * n + 12 * m + 80


# In order of first outgoing direction 0,1,2,3.
# (column x offset, column y, number of pairs along the uncut stub)
_STUBS = ((-9, 0, 9), (9, 0, 9), (5, 5, 10), (-5, -5, 10))


def _arm(slot, z, y, cut):
    """From hub to upper track. Trim corners at -X to Z and Z to Y."""
    x0, y0, _ = _STUBS[slot]
    runs = []
    if y0:
        runs.append([slot, 5 - slot, 5])
    lower = 2 if x0 < 0 else 0
    runs.append([0, 1, -x0 - lower] if x0 < 0 else [1, 0, x0])
    if lower:
        runs.append([3, 1, lower])
    runs.extend([[3, 0, z - lower - cut], [2, 0, cut], [2, 3, y - y0 - cut]])
    return runs


def _route(u, v, a, b, z, target):
    xa, ya, sa = _STUBS[a]
    xb, yb, sb = _STUBS[b]
    span = 24 * (v - u) + xb - xa
    # Pair count with track y=9 and both upper chamfers of size two.
    # Left contributions s-y-x-2[x<0] are (16,0,0,18). On the right,
    # s-y+x-2[x<0] gives (-2,18,10,8). Thus base is even, at most
    # 24(n-1) + 2(10+3(m-1)) + 14 + 36 = 24n+6m+40.
    base = sa + sb + span + 2 * z + 18 - ya - yb - 2 * (xa < 0) - 2 * (xb < 0) - 4
    # A third diagonal on the right saves one pair. If needed, it comes
    # with y >= 10, so even the shortest final Y run retains two pairs.
    extra = (target - base) % 2
    y = 9 + (target - base + extra) // 2
    runs = _arm(a, z, y, 2)
    runs.append([1, 0, span])
    runs.extend([j, i, k] for i, j, k in reversed(_arm(b, z, y, 2 + extra)))
    return [u, v, runs]


def compile_route(ports, word, length=None):
    """Compile without expanding the paths. Any even length from the bound works."""
    edges = _skeleton(ports, word)
    n = len(ports)
    bound = uniform_length(n, len(edges))
    if length is None:
        length = bound
    _check(type(length) is int and length >= bound and length % 2 == 0, "bad length")

    def slot(i, j):
        k = ports[i].index(j)
        return 1 - k if word[i] == "1" and k < 2 else k

    return {
        "format": "diamond-route-v1",
        "ports": list(map(list, ports)),
        "word": word,
        "length": length,
        "hubs": [[-24 * i, 24 * i, 0, 0] for i in range(n)],
        "edges": [
            _route(i, j, slot(i, j), slot(j, i), 10 + 3 * k, length // 2)
            for k, (i, j) in enumerate(edges)
        ],
    }


def _walk(start, runs):
    p = list(start)
    yield start
    for i, j, k in runs:
        for _ in range(k):
            p[i] += 1
            yield tuple(p)
            p[j] -= 1
            yield tuple(p)


def expand(record):
    """Decode to (points, bonds). Hubs come first, then interiors in edge order."""
    _check(
        isinstance(record, dict)
        and set(record) == {"format", "ports", "word", "length", "hubs", "edges"}
        and record["format"] == "diamond-route-v1",
        "invalid route format",
    )
    expected = _skeleton(record["ports"], record["word"])
    hubs, edges, length = record["hubs"], record["edges"], record["length"]
    _check(
        isinstance(hubs, list)
        and len(hubs) == len(record["ports"])
        and all(_integers(p, 4) and sum(p) == 0 for p in hubs),
        "bad hub coordinates",
    )
    _check(type(length) is int and length >= 2 and length % 2 == 0, "invalid length")
    _check(isinstance(edges, list) and len(edges) == len(expected), "wrong edge count")
    points = list(map(tuple, hubs))
    bonds = []
    for edge, (u, v) in zip(edges, expected, strict=True):
        _check(
            isinstance(edge, list)
            and len(edge) == 3
            and _integers(edge[:2], 2)
            and edge[:2] == [u, v],
            "wrong edge",
        )
        runs = edge[2]
        _check(
            isinstance(runs, list)
            and all(
                _integers(r, 3)
                and 0 <= r[0] < 4
                and 0 <= r[1] < 4
                and r[0] != r[1]
                and r[2] > 0
                for r in runs
            )
            and 2 * sum(r[2] for r in runs) == length,
            "bad run or unequal subdivision",
        )
        path = list(_walk(points[u], runs))
        _check(path[-1] == points[v], "path misses endpoint")
        start = len(points)
        points.extend(path[1:-1])
        bonds.extend(pairwise((u, *range(start, len(points)), v)))
    return points, bonds


def _neighbors(p):
    a, b, c, d = p
    s = 1 - 2 * sum(p)
    return ((a + s, b, c, d), (a, b + s, c, d), (a, b, c + s, d), (a, b, c, d + s))


def _vacancies(points, bonds):
    """Every prescribed bond is a step by decoding. Check the converse as well."""
    occupied = set(points)
    _check(len(occupied) == len(points), "two carbons coincide")
    vacancies = {}
    incidences = 0
    for p in points:
        for i, q in enumerate(_neighbors(p)):
            if q in occupied:
                incidences += 1
            else:
                _check(q not in vacancies, "vacancy with two parents")
                vacancies[q] = i
    _check(incidences == 2 * len(bonds), "extra carbon adjacency")
    return vacancies


def _contacts(vacancies):
    """Count unordered H pairs attaining the sharp different-parent bound.

    Write h = 154q + 45s e_i for the H pointing at q, where s is the
    step sign at q. Use the score 4||h-h'||² - (sum(h-h'))². For equal
    layers, the displacement q-r has squared norm >= 2. If exactly 2,
    dot product with s(e_i-e_j) is >= -1 unless the parents coincide.
    For squared norm >= 3 (either layer), 4(154 sqrt(3)-90)² - 64²
    already exceeds 106968. This leaves adjacent vacancies. Here the
    difference up to sign is 154e_k-45(e_i+e_j), k outside {i,j}.
    Equality requires i != j. Count each pair once from layer zero.
    """
    return sum(
        j != i
        for q, i in vacancies.items()
        if sum(q) == 0
        for r in _neighbors(q)
        if (j := vacancies.get(r)) is not None
    )


def _read_word(record, points):
    # Read actual outgoing vectors from the chain ends in the given charts.
    ports = record["ports"]
    directions = [{} for _ in ports]
    offset = len(ports)
    for u, v, _ in record["edges"]:
        first = points[offset]
        offset += record["length"] - 1
        last = points[offset - 1]
        directions[u][v] = STEPS[_neighbors(points[u]).index(first)]
        directions[v][u] = STEPS[_neighbors(points[v]).index(last)]
    out = []
    for i, row in enumerate(ports):
        if len(row) < 3:
            out.append("-")
            continue
        vectors = [directions[i][j] for j in row]
        if len(row) == 3:
            vectors.append(next(d for d in STEPS if d not in vectors))
        volume = orientation((0, 0, 0), vectors)
        _check(abs(volume) == 16, "degenerate frame")
        out.append("0" if volume > 0 else "1")
    return "".join(out)


def verify(record):
    """Audit a decoded certificate without invoking the compiler or its layout rules."""
    points, bonds = expand(record)
    vacancies = _vacancies(points, bonds)
    word = _read_word(record, points)
    _check(word == record["word"], "wrong frame determinant")
    count = _contacts(vacancies)
    _check(count > 0, "no witness for the claimed minimum")
    return {
        "hubs": len(record["ports"]),
        "edges": len(record["edges"]),
        "word": word,
        "length": record["length"],
        "carbons": len(points),
        "cc_bonds": len(bonds),
        "hydrogens": len(vacancies),
        "different_parent_hh_min_angstrom2": "106968/30000",
        "min_pairs": count,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "input", type=Path, help="skeleton JSON or compiled route with --verify"
    )
    parser.add_argument("--length", type=int, help="optional larger even length")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--verify", action="store_true", help="verify existing route only"
    )
    mode.add_argument(
        "--output", type=Path, help="write verified route to a new JSON file"
    )
    args = parser.parse_args()
    data = read_json(args.input)
    if args.verify:
        if args.length is not None:
            parser.error("--length only applies to compilation")
        record = data
    else:
        if not isinstance(data, dict) or set(data) != {"ports", "word"}:
            parser.error("expected ports and word")
        record = compile_route(data["ports"], data["word"], args.length)
    summary = verify(record)
    if args.output:
        with args.output.open("x", encoding="utf-8") as stream:
            json.dump(record, stream, separators=(",", ":"))
            stream.write("\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
