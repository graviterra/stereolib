"""Solve indexed exact cover from a compressed, marked diamond-lattice graph.

Input is a JSON problem with universe and sets. --export writes record.json.
Read it back with --record, optionally supplying the problem to bind the
indices and recover the count and witness. Only the listed zero-based CH
hubs are measured. Other junctions have coordinates but no assigned reading.

diamond-cover-v1 stores the hubs, length and edge runs of diamond-route-v1,
plus the marked subset. It stores neither port charts nor hands. Replay
checks membership in the compiler's family by regeneration, without expanding
the chains. Search for the minimum odd product can still be exponential.
"""

import argparse
import json
from pathlib import Path

import moving_cover
from carbon_cover import encode
from diamond_cycle import STEPS, orientation
from diamond_route import compile_route
from exact_cover import read_cli_problem, read_json


def indexed_graph(model, copies):
    """Transport RDKit's implicit-H-last hands to increasing neighbour order."""
    adj, hands = moving_cover.parse(moving_cover.splice(model.rows, copies))
    for i in hands:
        a, b, c = adj[i]
        hands[i] ^= (a > b) ^ (a > c) ^ (b > c)
    return list(map(sorted, adj)), hands


def _record(adj, word, marked, length):
    route = compile_route(adj, word, length)
    return {
        "format": "diamond-cover-v1",
        "marked": sorted(marked),
        "length": route["length"],
        "hubs": route["hubs"],
        "edges": route["edges"],
    }


def _ints(row, size):
    # JSON booleans and floats must never compare equal to coordinates.
    return (
        isinstance(row, list)
        and len(row) == size
        and all(type(x) is int for x in row)
    )


def decode(record):
    """Check a compressed certificate and read its projected signed graph."""
    if (
        not isinstance(record, dict)
        or set(record) != {"format", "marked", "length", "hubs", "edges"}
        or record["format"] != "diamond-cover-v1"
    ):
        raise ValueError("expected a diamond-cover-v1 record")
    marked, hubs, edges = record["marked"], record["hubs"], record["edges"]
    if (
        type(record["length"]) is not int
        or not isinstance(hubs, list)
        or not all(_ints(p, 4) for p in hubs)
        or not isinstance(edges, list)
        or not isinstance(marked, list)
        or not marked
        or not all(type(i) is int and 0 <= i < len(hubs) for i in marked)
    ):
        raise ValueError("invalid length, hubs, edges or markings")
    directions = [{} for _ in hubs]
    for edge in edges:
        if (
            not isinstance(edge, list)
            or len(edge) != 3
            or not _ints(edge[:2], 2)
            or not 0 <= edge[0] < edge[1] < len(hubs)
        ):
            raise ValueError("invalid edge")
        u, v, runs = edge
        if not isinstance(runs, list) or not runs or not all(_ints(r, 3) for r in runs):
            raise ValueError("invalid edge runs")
        # A run repeats +e_i,-e_j. The last step reversed at v is +e_j.
        directions[u][v] = runs[0][0]
        directions[v][u] = runs[-1][1]

    adj = list(map(sorted, directions))
    word = []
    for i, row in enumerate(adj):
        if len(row) == 2:
            word.append("-")
            continue
        if len(row) != 3:
            raise ValueError("expected CH or CH2")
        slots = [directions[i][j] for j in row]
        if set(slots) != {0, 1, 2}:
            raise ValueError("invalid CH directions")
        ligands = [STEPS[k] for k in slots] + [STEPS[3]]  # vacant direction is H
        word.append("0" if orientation((0, 0, 0), ligands) > 0 else "1")
    if any(word[i] == "-" for i in marked):
        raise ValueError("expected CH markings")
    hands = {i: int(word[i]) for i in marked}
    # Check every run, hub and edge, including the unmeasured junctions.
    if _record(adj, "".join(word), hands, record["length"]) != record:
        raise ValueError("record differs from regenerated uniform route")
    return adj, hands


def _measure(record, graph):
    report, basis = moving_cover.probe_graph(*graph)
    n, m, length = report["carbons"], len(record["edges"]), record["length"]
    carbons = n + m * (length - 1)
    report.update(
        hubs=n,
        edges=m,
        length=length,
        carbons=carbons,
        cc_bonds=m * length,
        hydrogens=4 * carbons - 2 * m * length,
    )
    return report, basis


def replay(record, problem=None):
    """Measure the record alone, or bind it to the indexed input for decoding."""
    graph = decode(record)
    report, basis = _measure(record, graph)
    if problem is None:
        return report
    model = encode(problem)
    copies = report["sections"]
    if graph != indexed_graph(model, copies):
        raise ValueError("indexed marked graph differs from the input encoding")
    return moving_cover.infer(problem, model, copies, report, basis)


def solve(problem, copies=3, export=None, length=None):
    model = encode(problem)
    adj, hands = indexed_graph(model, copies)
    word = "".join(
        "-" if len(row) == 2 else str(hands.get(i, 0)) for i, row in enumerate(adj)
    )
    record = _record(adj, word, hands, length)
    graph = decode(record)
    if graph != (adj, hands):
        raise ArithmeticError("route changed the signed marked graph")
    result = moving_cover.infer(problem, model, copies, *_measure(record, graph))
    if export:
        export.mkdir(parents=True)
        with (export / "record.json").open("x", encoding="ascii") as stream:
            json.dump(record, stream, separators=(",", ":"))
            stream.write("\n")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path, nargs="?")
    parser.add_argument("--record", type=Path, help="replay a compressed record")
    parser.add_argument("--sections", type=int, help="odd, at least 3 (default 3)")
    parser.add_argument("--length", type=int, help="optional larger even bond count")
    parser.add_argument("--export", type=Path, help="new directory for record.json")
    args = parser.parse_args()
    try:
        problem = read_cli_problem(args.problem) if args.problem else None
        if args.record:
            if any(x is not None for x in (args.sections, args.length, args.export)):
                parser.error("compilation options cannot be used with --record")
            result = replay(read_json(args.record), problem)
        elif problem is not None:
            copies = args.sections if args.sections is not None else 3
            result = solve(problem, copies, args.export, args.length)
        else:
            parser.error("supply a problem or --record")
        print(json.dumps(result, indent=2))
    except (ValueError, ArithmeticError, OSError, RuntimeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
