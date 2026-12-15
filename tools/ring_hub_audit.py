"""Audit the three-site hub reduction by integer sphere intersections.

With no arguments, exhaust one- and two-clause ordered 3SAT formulas on
two variables. Check all projections of satisfying not-all-equal (NAE)
words and an integer placement for each satisfying input word. Separately
check every hub branch for formulas in which only the first variable
occurs. Both variables remain declared, so the unused second variable
doubles the layout count. The local search is exhaustive on the scaled
integer grid only. The real existence theorem and the count modulo
proper motion are proved separately in Lean.

Use --input FILE for a JSON object such as
{"variables": 2, "clauses": [[1, -2, 1]], "assignment": [true, false]}.
Literals are signed one-based indices. The assignment is optional. Without
it the output is the graph alone, with no satisfiability decision. Site
indices are zero-based. The measurements retain loops and reversed anchor
entries in the order of Copies.integerGraph. Each [i, j, d] prescribes
squared distance d. Integer coordinates are four times the original
coordinates and squared distances are sixteen times the original values.
"""

import argparse
import json
from collections.abc import Iterator, Sequence
from itertools import product
from math import isqrt
from pathlib import Path
from typing import TypeAlias, cast

Clause: TypeAlias = tuple[int, int, int]
Clauses: TypeAlias = Sequence[Clause]
Word: TypeAlias = tuple[bool, ...]
Point: TypeAlias = tuple[int, int, int]
Leg: TypeAlias = tuple[int, int, int]  # two site indices and a squared distance
HubTable: TypeAlias = dict[Word, list[Point]]

ANCHORS: tuple[Point, ...] = ((0, 0, 0), (4, 0, 0), (0, 4, 0))
LEG = 41


def words(n: int) -> Iterator[Word]:
    return product((False, True), repeat=n)


def value(bits: Word, lit: int) -> bool:
    return bits[abs(lit) - 1] != (lit < 0)


def satisfies(clauses: Clauses, bits: Word) -> bool:
    return all(any(value(bits, lit) for lit in clause) for clause in clauses)


def nae(clauses: Clauses, bits: Word) -> bool:
    return all(len({value(bits, lit) for lit in clause}) == 2 for clause in clauses)


def expand(n: int, clauses: Clauses) -> tuple[int, list[Clause]]:
    reference = n + len(clauses) + 1
    triples: list[Clause] = []
    for aux, (a, b, c) in enumerate(clauses, n + 1):
        triples.extend(((a, b, aux), (-aux, c, reference)))
    return reference, triples


def extend(clauses: Clauses, bits: Word) -> Word:
    aux = tuple(not (value(bits, a) or value(bits, b)) for a, b, _ in clauses)
    return bits + aux + (False,)


def squared(a: Point, b: Point) -> int:
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2


def hubs(pattern: Word) -> list[Point]:
    """Solve three integer sphere equations about the middle projection."""
    tips = [(x, 0, 4 if s else -4) for s, x in zip(pattern, (-4, 0, 4), strict=True)]
    radius = isqrt(LEG)
    points = []
    for x, y, dz in product(range(-radius, radius + 1), repeat=3):
        site = (x, y, tips[1][2] + dz)
        if all(squared(site, tip) == LEG for tip in tips):
            points.append(site)
    return points


def hub_table() -> HubTable:
    table = {s: hubs(s) for s in words(3)}
    for pattern, points in table.items():
        expected = 0 if len(set(pattern)) == 1 else 2
        if len(points) != expected:
            raise AssertionError(f"unexpected integer hub solutions for {pattern}")
        if points:
            (x, y, z), other = points
            if y >= 0 or (x, -y, z) != other:
                raise AssertionError(f"unpaired hub positions for {pattern}")
    return table


def literal_site(lit: int) -> int:
    return 3 + 2 * (abs(lit) - 1) + (lit < 0)


def measurements(size: int, triples: Clauses) -> list[Leg]:
    """Build the graph without seeing an assignment or a hub placement."""
    slots = size + 3 * len(triples)
    core = 3 + 2 * slots
    edges: list[Leg] = []
    for j, anchor in enumerate(ANCHORS):
        edges.extend((i, j, squared(point, anchor)) for i, point in enumerate(ANCHORS))
        for i in range(slots):
            d = (4 * (i + 2) - anchor[0]) ** 2 + anchor[1] ** 2 + 16
            edges.extend(((3 + 2 * i, j, d), (4 + 2 * i, j, d)))
    for j, triple in enumerate(triples):
        for k, lit in enumerate(triple):
            copy = size + 3 * j + k + 1
            site = literal_site(copy)
            edges.append((site, literal_site(lit), 16 * (copy - abs(lit)) ** 2))
            edges.append((core + j, site, LEG))
    return edges


def placement(
    triples: Clauses, bits: Word, table: HubTable, choices: Word
) -> list[Point]:
    copied = tuple(value(bits, lit) for triple in triples for lit in triple)
    xyz = list(ANCHORS)
    for i, bit in enumerate(bits + copied):
        x, z = 4 * (i + 2), 4 if bit else -4
        xyz.extend(((x, 0, z), (x, 0, -z)))
    for j, side in enumerate(choices):
        dx, y, z = table[copied[3 * j : 3 * j + 3]][side]
        xyz.append((4 * (len(bits) + 3 * j + 3) + dx, y, z))
    return xyz


def check_graph(n: int, m: int, edges: Sequence[Leg]) -> int:
    count = 5 + 2 * n + 16 * m
    limit = 16 * ((n + 7 * m + 2) ** 2 + 2)
    if len(edges) != 15 + 6 * n + 54 * m:
        raise AssertionError("measurement count mismatch")
    for i, j, d in edges:
        if not (0 <= i < count and 0 <= j < count and 0 <= d <= limit):
            raise AssertionError(f"measurement out of bounds at {(i, j, d)}")
    return count


def verify(n: int, m: int, edges: Sequence[Leg], xyz: Sequence[Point]) -> None:
    if len(xyz) != 5 + 2 * n + 16 * m or len(set(xyz)) != len(xyz):
        raise AssertionError("incorrect site count or a collision")
    if max(abs(x) for p in xyz for x in p) > 4 * (n + 7 * m + 2):
        raise AssertionError("coordinate bound exceeded")
    for i, j, d in edges:
        if squared(xyz[i], xyz[j]) != d:
            raise AssertionError(f"failed squared distance {d} at {(i, j)}")


def audit(table: HubTable) -> dict[str, object]:
    counts = []
    literals = (-2, -1, 1, 2)
    all_clauses = tuple(product(literals, literals, literals))
    for m in (1, 2):
        formulas = feasible = witnesses = exhaustive = layouts = measurements_tested = 0
        for clauses in product(all_clauses, repeat=m):
            formulas += 1
            size, triples = expand(2, clauses)
            edges = measurements(size, triples)
            check_graph(2, m, edges)
            sat = {s for s in words(2) if satisfies(clauses, s)}
            valid = [s for s in words(size) if nae(triples, s)]
            projections = {(s[0] != s[-1], s[1] != s[-1]) for s in valid}
            if sat != projections:
                raise AssertionError(f"projection mismatch for {clauses}")
            feasible += bool(sat)
            for s in sat:
                bits = extend(clauses, s)
                if bits not in valid:
                    raise AssertionError(f"invalid extension for {clauses} and {s}")
                xyz = placement(triples, bits, table, (True,) * len(triples))
                verify(2, m, edges, xyz)
                witnesses += 1
                measurements_tested += len(edges)

            # Exhaust all choices when only the first input variable occurs.
            if all(abs(lit) == 1 for clause in clauses for lit in clause):
                exhaustive += 1
                seen = set()
                for bits, choices in product(valid, words(len(triples))):
                    xyz = placement(triples, bits, table, choices)
                    verify(2, m, edges, xyz)
                    seen.add(tuple(xyz))
                    measurements_tested += len(edges)
                if len(seen) != len(valid) * 2 ** len(triples):
                    raise AssertionError(f"duplicate normalized layouts for {clauses}")
                layouts += len(seen)
        counts.append(
            {
                "clauses": m,
                "formulas": formulas,
                "satisfiable": feasible,
                "unsatisfiable": formulas - feasible,
                "satisfying_input_words_checked": witnesses,
                "first_variable_only_formulas": exhaustive,
                "first_variable_only_layouts_checked": layouts,
                "measurement_checks_including_repeats": measurements_tested,
            }
        )
    return {
        "variables": 2,
        "ordered_formulas": counts,
        "squared_leg": LEG,
        "integer_hub_offsets": {
            "".join("+" if s else "-" for s in bits): points
            for bits, points in table.items()
        },
    }


def export(data: object, table: HubTable) -> dict[str, object]:
    if not isinstance(data, dict) or set(data) - {"variables", "clauses", "assignment"}:
        raise ValueError("expected only variables, clauses and optional assignment")
    data = cast(dict[str, object], data)
    n, raw_clauses = data.get("variables"), data.get("clauses")
    if type(n) is not int or n < 0 or not isinstance(raw_clauses, list):
        raise ValueError("expected a nonnegative variable count and a list of clauses")
    clauses: list[Clause] = []
    for triple in raw_clauses:
        if (
            not isinstance(triple, list)
            or len(triple) != 3
            or any(type(i) is not int or not 1 <= abs(i) <= n for i in triple)
        ):
            raise ValueError(
                "each clause needs three nonzero signed literal indices in range"
            )
        clauses.append(cast(Clause, tuple(triple)))
    assignment: Word | None = None
    if "assignment" in data:
        bits = data["assignment"]
        if (
            not isinstance(bits, list)
            or len(bits) != n
            or any(type(x) is not bool for x in bits)
        ):
            raise ValueError("assignment must contain one Boolean per variable")
        assignment = cast(Word, tuple(bits))
        if not satisfies(clauses, assignment):
            raise ValueError("the supplied assignment violates a clause")

    size, triples = expand(n, clauses)
    edges = measurements(size, triples)
    result: dict[str, object] = {
        "site_index_base": 0,
        "sites": check_graph(n, len(clauses), edges),
        "input": data,
        "nae_clauses": triples,
        "coordinate_scale": 4,
        "squared_distance_scale": 16,
        "measurements": edges,
    }
    if assignment is not None:
        extended = extend(clauses, assignment)
        xyz = placement(triples, extended, table, (True,) * len(triples))
        verify(n, len(clauses), edges, xyz)
        result.update(nae_assignment=extended, xyz=xyz)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="3SAT JSON file to convert")
    args = parser.parse_args()
    table = hub_table()
    if args.input is None:
        result = audit(table)
    else:
        try:
            result = export(json.loads(args.input.read_text(encoding="utf-8")), table)
        except (OSError, ValueError) as exc:
            parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
