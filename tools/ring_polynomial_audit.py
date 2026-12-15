"""Exact integer replay of a candidate linear-length shape row.

The row uses three sampled Gram kernels and a sampled orientation
determinant. This is a separate reduction from the full distance and
volume row of UniversalOrbitFingerprintCompact.lean. For a fixed marking
we evaluate the same triangular family of products on the reduced rows.
We compare both the products and the rows against direct tests of every
distance and anchored triple determinant.

An optional JSON input supplies xyz (integer triples), kind (nonnegative
integer site colors, default all distinct), bond (square matrix of
nonnegative integer directed edge colors, default all zero), and other
(optional second coordinate frame with the same marking). Without an
input, run the built-in controls and deterministic small-graph replay.
Suitable for small color classes. This tests the product of their
factorials in candidate permutations before filtering by bonds. Costs can
grow factorially and exact products may have many thousands of bits.
"""

import argparse
import json
from collections import defaultdict
from collections.abc import Iterator
from itertools import combinations, permutations
from math import prod
from pathlib import Path
from random import Random
from typing import Any

Point = tuple[int, int, int]
Frame = tuple[Point, ...]
Row = tuple[int, ...]
CHANNELS = (1, 3, 5)


def sub(x: Point, y: Point) -> Point:
    return x[0] - y[0], x[1] - y[1], x[2] - y[2]


def dot(x: Point, y: Point) -> int:
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def det(a: Point, b: Point, c: Point) -> int:
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        + a[1] * (b[2] * c[0] - b[0] * c[2])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def direct(x: Frame) -> Row:
    """Reference test. Omit the redundant orderings and zero repeats."""
    lengths = tuple(dot(sub(a, b), sub(a, b)) for a, b in combinations(x, 2))
    volumes = tuple(
        det(sub(a, x[0]), sub(b, x[0]), sub(c, x[0]))
        for a, b, c in combinations(x[1:], 3)
    )
    return lengths + volumes


def polynomial(x: Frame, t: int) -> Point:
    a = b = c = 0
    for i in range(len(x) - 1, 0, -1):
        u, v, w = sub(x[i], x[0])
        a, b, c = u + t * a, v + t * b, w + t * c
    return a, b, c


def kernel(x: Frame, r: int) -> Row:
    return tuple(
        dot(polynomial(x, t), polynomial(x, t << r))
        for t in range(2 * max(len(x) - 2, 0) + 1)
    )


def compressed(x: Frame) -> Row:
    gram = tuple(k for r in CHANNELS for k in kernel(x, r))
    orientation = tuple(
        det(polynomial(x, t), polynomial(x, 2 * t), polynomial(x, 4 * t))
        for t in range(3 * max(len(x) - 2, 0) + 1)
    )
    return gram + orientation


def horner(row: Row, t: int) -> int:
    value = 0
    for c in reversed(row):
        value = c + t * value
    return value


def triangle(rows: list[Row]) -> Iterator[tuple[int, int, int]]:
    """Sample each (s,t) once. Compute each set of row values only once per t."""
    if not rows:
        return
    p, d = len(rows), len(rows[0])
    if any(len(r) != d for r in rows):
        raise ValueError("unequal row lengths")
    degree = max(d - 1, 0)
    for t in range(p * degree + 1):
        values = [horner(row, t) for row in rows]
        for s in range(p):
            if t > (p - s) * degree:
                break
            yield s, t, prod(s - v for v in values)


def group(kind: list[int], bond: list[list[int]]) -> Iterator[Row]:
    buckets = defaultdict(list)
    for i, color in enumerate(kind):
        buckets[color].append(i)
    blocks = [b for b in buckets.values() if len(b) > 1]
    perm = list(range(len(kind)))

    def extend(k: int) -> Iterator[Row]:
        if k == len(blocks):
            if all(
                bond[i][j] == bond[u][v]
                for i, u in enumerate(perm)
                for j, v in enumerate(perm)
            ):
                yield tuple(perm)
            return
        for order in permutations(blocks[k]):
            for i, j in zip(blocks[k], order, strict=True):
                perm[i] = j
            yield from extend(k + 1)

    yield from extend(0)


def family(x: Frame, perms: list[Row]) -> list[Row]:
    return [compressed(tuple(x[i] for i in p)) for p in perms]


def compare(x: Frame, rows: list[Row], y: Frame, perms: list[Row]) -> int:
    """Count differing probes. A zero count must agree with both exact tests."""
    target = direct(x)
    match = any(target == direct(tuple(y[i] for i in p)) for p in perms)
    other = family(y, perms)
    differences = sum(
        a != b for a, b in zip(triangle(rows), triangle(other), strict=True)
    )
    if match != (differences == 0) or match != (sorted(rows) == sorted(other)):
        raise ArithmeticError("inconsistent marked shape classifiers")
    return differences


def _matrix(rows: Any, n: int, d: int, *, signed: bool) -> bool:
    return (
        isinstance(rows, list)
        and len(rows) == n
        and all(
            isinstance(row, list)
            and len(row) == d
            and all(type(v) is int and (signed or v >= 0) for v in row)
            for row in rows
        )
    )


def analyze(data: Any) -> dict[str, Any]:
    if (
        not isinstance(data, dict)
        or not isinstance(data.get("xyz"), list)
        or set(data) - {"xyz", "other", "bond", "kind"}
    ):
        raise ValueError("expected xyz with optional other, bond and kind")
    n = len(data["xyz"])
    for field in ("xyz", "other"):
        if field in data and not _matrix(data[field], n, 3, signed=True):
            raise ValueError(f"expected {n} integer triples for {field}")
    x: Frame = tuple((a, b, c) for a, b, c in data["xyz"])
    kind = data.get("kind", list(range(n)))
    bond = data.get("bond", [[0] * n for _ in range(n)])
    if not _matrix([kind], 1, n, signed=False) or not _matrix(bond, n, n, signed=False):
        raise ValueError("expected nonnegative integer colors and square bond matrix")
    perms = list(group(kind, bond))
    rows = family(x, perms)
    p, d = len(rows), len(rows[0])
    diff = compare(x, rows, tuple((-a, -b, -c) for a, b, c in x), perms)
    result = {
        "n": n,
        "automorphisms": p,
        "full_width": n**2 + n**3,
        "row_width": d,
        "probes": p + (d - 1) * p * (p + 1) // 2,
        "nonzero_mirror_differences": diff,
        "chiral": bool(diff),
    }
    if "other" in data:
        y = tuple((a, b, c) for a, b, c in data["other"])
        result["other_matches"] = compare(x, rows, y, perms) == 0
    return result


def collision(omit: int) -> tuple[Frame, Frame]:
    """Two remaining K curves agree identically. W need not agree.

    For F(t) = (1+t) ∏ (t-q)(qt-1), q=2^r for each retained r,
    the Gram difference has sole anti-diagonal 2 times F's coefficients.
    Consequently the kernel difference at scale q is 2 t^5 F(q).
    """
    i, j = (1 << r for r in CHANNELS if r != omit)
    a = i * j
    b = a - i * (j * j + 1) - j * (i * i + 1)
    c = b + a + (i * i + 1) * (j * j + 1)
    start = ((0, 0, 0), (a, 0, 0), (0, b, 0), (0, 0, c))
    return start + ((0, 0, 1), (0, 1, 0), (1, 0, 0)), start + (
        (0, 0, -1),
        (0, -1, 0),
        (-1, 0, 0),
    )


def examples() -> dict[str, Any]:
    tetra = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
    cases = {
        "empty": {"xyz": []},
        "labelled": {"xyz": tetra},
        "one_swap": {"xyz": tetra, "kind": [0, 0, 1, 2]},
        "regular": {"xyz": tetra, "kind": [0] * 4},
        "planar": {"xyz": [[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0]]},
        "repeats": {"xyz": [[0, 0, 0]] * 6 + tetra},
    }
    controls = {key: analyze(case) for key, case in cases.items()}
    rng = Random(731)
    count = matches = 0
    for n in range(1, 7):
        for k in range(12):
            x = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(n)]
            kind = [i // 2 for i in range(n)]
            bond = [
                [rng.randrange(3) if k % 2 else 0 for _ in range(n)] for _ in range(n)
            ]
            perm = rng.choice(list(group(kind, bond)))
            y = [[x[i][1] + 7, -x[i][0], x[i][2] - 3] for i in perm]
            if k % 3 == 0:
                y[0][0] += 1
            result = analyze({"xyz": x, "kind": kind, "bond": bond, "other": y})
            matches += result["other_matches"]
            count += 1
    for r in CHANNELS:
        x, y = collision(r)
        if [j for j in CHANNELS if kernel(x, j) != kernel(y, j)] != [r]:
            raise ArithmeticError("failed omitted-kernel control")
    return {
        "controls": controls,
        "random_pairs": count,
        "random_matches": matches,
        "omitted_kernel_controls": len(CHANNELS),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frame", type=Path, nargs="?")
    path = parser.parse_args().frame
    try:
        result = (
            examples()
            if path is None
            else analyze(json.loads(path.read_text(encoding="utf-8")))
        )
    except (OSError, ValueError) as e:
        parser.error(str(e))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
