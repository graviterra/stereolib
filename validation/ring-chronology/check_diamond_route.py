"""Replay equal-length diamond subdivisions with exact, static coordinates.

Standard Python. With --export NEW_DIRECTORY save compact coordinate records
and a summary. Verify individual files with tools/diamond_route.py --verify.
"""

import argparse
import ast
import json
import sys
from itertools import combinations, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from cage_hands import NEIGHBORS
from diamond_route import compile_route, expand, verify
from exact_cover import read_json


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def cage():
    """Read only the literal PAIR, avoiding RDKit and igraph imports."""
    source = Path(__file__).resolve().parents[2] / "tools" / "cage_blocks.py"
    parsed = ast.parse(source.read_text(encoding="utf-8"))
    (pair,) = (
        ast.literal_eval(node.value)
        for node in parsed.body
        if isinstance(node, ast.Assign)
        and any(isinstance(t, ast.Name) and t.id == "PAIR" for t in node.targets)
    )
    ports = tuple(tuple(15 + j for j in ns) for ns in NEIGHBORS) + NEIGHBORS
    check(len(pair) == 2 and pair[0] != pair[1], "missing cage pair")
    return ports, pair


def exhaustive_small(record, result):
    """All carbon pairs and all distinct-parent H pairs, without gap classification."""
    points, bonds = expand(record)
    adj = [set() for _ in points]
    for i, j in bonds:
        adj[i].add(j)
        adj[j].add(i)
    for i, j in combinations(range(len(points)), 2):
        distance = sum(abs(x - y) for x, y in zip(points[i], points[j], strict=True))
        check((distance == 1) == (j in adj[i]), "wrong induced graph")
        check((distance == 2) == bool(adj[i] & adj[j]), "wrong common neighbour")
    hydrogens = []
    for i, p in enumerate(points):
        step = 1 - 2 * sum(p)
        for k in range(4):
            if all(points[j][k] == p[k] for j in adj[i]):
                h = [154 * x for x in p]
                h[k] += 109 * step
                hydrogens.append((i, h))
    best, count = None, 0
    for (i, a), (j, b) in combinations(hydrogens, 2):
        if i != j:
            # Gram matrix of the tetrahedron is 4I-J.
            d = [x - y for x, y in zip(a, b, strict=True)]
            score = 4 * sum(x * x for x in d) - sum(d) ** 2
            if best is None or score < best:
                best, count = score, 1
            elif score == best:
                count += 1
    check(len(hydrogens) == result["hydrogens"], "wrong H count")
    check((best, count) == (106968, result["min_pairs"]), "quadratic H audit disagrees")


def rejects(call, reason):
    try:
        call()
    except ValueError as exc:
        check(reason in str(exc), f"expected {reason}, got {exc}")
        return
    raise ArithmeticError(f"failed to reject {reason}")


def negative_controls():
    pair = [[1], [0]]
    with TemporaryDirectory() as folder:
        path = Path(folder) / "ambiguous.json"
        path.write_text('{"word":"00",' + json.dumps(compile_route(pair, "--"))[1:])
        rejects(lambda: verify(read_json(path)), "repeated JSON object key")
    rejects(lambda: compile_route(pair, "00"), "frame sign")
    rejects(lambda: compile_route(pair, "--", 189), "length")
    rejects(lambda: compile_route([[1, 1], [0]], "--"), "simple")
    rejects(lambda: compile_route([[1], [0], [0]], "---"), "asymmetric")
    rejects(lambda: compile_route([[1], [0], [3], [2]], "----"), "disconnected")
    k4 = compile_route(complete_graph(4), "0101")
    rejects(lambda: verify(dict(k4, word="1101")), "determinant")
    rejects(lambda: verify(dict(k4, length=k4["length"] + 2)), "unequal")
    k4["hubs"][0] = [0, 0, -1, 1]
    rejects(lambda: verify(k4), "endpoint")
    # Even paths along (parts of) a chair hexagon. Force each defect in
    # isolation while preserving the declared endpoint and the path length.
    for labels, error in (
        ("0110", "coincide"),
        ("0120", "two parents"),
        ("012013", "extra carbon adjacency"),
        ("0101", "no witness"),
    ):
        r = compile_route(pair, "--")
        r["length"] = len(labels)
        r["edges"][0][2] = [
            [int(i), int(j), 1] for i, j in zip(labels[::2], labels[1::2], strict=True)
        ]
        for k in range(4):
            r["hubs"][1][k] = labels[::2].count(str(k)) - labels[1::2].count(str(k))
        rejects(lambda r=r: verify(r), error)


def complete_graph(n):
    return [[j for j in range(n) if i != j] for i in range(n)]


def shuffled_graph(rng, n):
    order = list(range(n))
    rng.shuffle(order)
    ports = [[] for _ in order]

    def link(i, j):
        ports[i].append(j)
        ports[j].append(i)

    for k, j in enumerate(order[1:], 1):
        link(j, rng.choice([i for i in order[:k] if len(ports[i]) < 4]))
    for i, j in combinations(order, 2):
        if (
            j not in ports[i]
            and max(len(ports[i]), len(ports[j])) < 4
            and rng.randrange(2)
        ):
            link(i, j)
    for row in ports:
        rng.shuffle(row)
    word = "".join(rng.choice("01") if len(row) >= 3 else "-" for row in ports)
    return ports, word


def audit(ports, word, extra=0):
    n = len(ports)
    m = sum(map(len, ports)) // 2
    length = 48 * n + 12 * m + 80 + extra
    record = compile_route(ports, word, length if extra else None)
    result = verify(json.loads(json.dumps(record)))
    check(record["ports"] == list(map(list, ports)), "changed port charts")
    check(
        result["word"] == word and result["length"] == length, "wrong frames or length"
    )
    c = n + m * (length - 1)
    check(result["carbons"] == c and result["cc_bonds"] == m * length, "wrong size")
    check(result["hydrogens"] == 4 * c - 2 * m * length, "wrong valence")
    # Regression for these layouts. Counts come from the independent vacancy scan.
    expected = sum((0, 6, 11, 22, 34)[len(row)] for row in ports)
    check(result["min_pairs"] == expected, "changed nearest contact count")
    return record, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, metavar="NEW_DIRECTORY")
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
    negative_controls()
    examples = {}

    def example(name, ports, word):
        record, summary = audit(ports, word)
        examples[name] = summary
        if args.export:
            path = args.export / f"{name}.json"
            path.write_text(
                json.dumps(record, separators=(",", ":")) + "\n", encoding="utf-8"
            )
            check(
                verify(json.loads(path.read_text(encoding="utf-8"))) == summary,
                "readback",
            )
        return record, summary

    exhaustive_small(*example("one-edge", [[1], [0]], "--"))
    example("triangle", complete_graph(3), "---")
    example("k4", complete_graph(4), "0101")
    example("k5", complete_graph(5), "10101")
    ports, pair = cage()
    for k, word in enumerate(pair):
        example(f"cage-{k}", ports, word)

    for n in (4, 5):
        for bits in product("01", repeat=n):
            for extra in (0, 2):  # both parities of the number of step pairs
                audit(complete_graph(n), "".join(bits), extra)
    # Exercise all 16 combinations of two endpoint directions on edge 0--1.
    for a, b in product(range(4), repeat=2):
        ports = complete_graph(5)
        for i, pos in enumerate((a, b)):
            ports[i].insert(pos, ports[i].pop(0))
        audit(ports, "00000", 2)
    rng = Random(20261212)
    for n in range(3, 11):
        for k in range(6):
            audit(*shuffled_graph(rng, n), 2 * k)

    report = {
        "examples": examples,
        "all_words_at_two_lengths": {"k4": 16, "k5": 32},
        "ordered_slot_pairs": 16,
        "shuffled_graphs": 48,
    }
    text = json.dumps(report, sort_keys=True, indent=2)
    if args.export:
        (args.export / "summary.json").write_text(text + "\n", encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
