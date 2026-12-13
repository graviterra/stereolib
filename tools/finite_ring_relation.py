"""Encode a conjunction of finite bit tables as a ring pair-count panel.

Input JSON uses width and constraints. Each constraint has a list of distinct
zero-based columns and a list of allowed binary strings in that column order.
Every table is evaluated on the same whole word. With --solve the exact
cover solver certifies the number of words, possibly at exponential cost.
"""

import argparse
import json
from pathlib import Path

import exact_cover
import radial_exact_cover as radial


def as_cover(data):
    """One optional row per bit, one mandatory choice per table."""
    if type(data) is not dict or set(data) != {"width", "constraints"}:
        raise ValueError("expected width and constraints")
    width, tables = data["width"], data["constraints"]
    if type(width) is not int or width < 0 or type(tables) is not list:
        raise ValueError("nonnegative width and array of constraints required")
    rows = [[] for _ in range(width)]
    next_item = 0
    for table in tables:
        if type(table) is not dict or set(table) != {"columns", "allowed"}:
            raise ValueError("expected columns and allowed words")
        cols, allowed = table["columns"], table["allowed"]
        if (
            type(cols) is not list
            or any(type(j) is not int or not 0 <= j < width for j in cols)
            or len(set(cols)) != len(cols)
        ):
            raise ValueError("invalid or repeated column")
        if (
            type(allowed) is not list
            or any(
                type(w) is not str or len(w) != len(cols) or set(w) - {"0", "1"}
                for w in allowed
            )
            or len(set(allowed)) != len(allowed)
        ):
            raise ValueError("invalid or repeated allowed word")
        selector = next_item
        # At each occurrence the bit and the table's zero flag sum to one.
        for j, col in enumerate(cols, 1):
            rows[col].append(selector + j)
        for word in allowed:
            rows.append(
                [selector, *(selector + j for j, b in enumerate(word, 1) if b == "0")]
            )
        next_item += len(cols) + 1
    return {"universe": list(range(next_item)), "sets": rows}


def compile_panel(data):
    instance = as_cover(data)
    _, _, _, positions, _ = radial.layout(instance, population=True)
    return {
        "measurements": radial.problem(instance, population=True),
        "bit_lags": positions[: data["width"]],
    }


def recover(data, outer):
    cover = set(radial.decode(as_cover(data), outer, population=True))
    return "".join(str(int(i in cover)) for i in range(data["width"]))


def solve(data):
    instance = as_cover(data)
    output = radial.solve(instance, population=True)
    outer = output["outer_witness"]
    answer = compile_panel(data)
    answer.update(
        {
            "instance": instance,
            "proof": output["exact_cover"],
            "count": output["dihedral_classes"],
            "outer_witness": outer,
            "word": None if outer is None else recover(data, outer),
        }
    )
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("relation", type=Path)
    options = parser.add_mutually_exclusive_group()
    options.add_argument(
        "--solve", action="store_true", help="also solve and include a certificate"
    )
    options.add_argument(
        "--decode", type=Path, help="JSON array of occupied outer mark indices"
    )
    args = parser.parse_args()
    data = exact_cover.read_json(args.relation)
    if args.solve:
        result = solve(data)
    elif args.decode:
        result = {"word": recover(data, exact_cover.read_json(args.decode))}
    else:
        result = compile_panel(data)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
