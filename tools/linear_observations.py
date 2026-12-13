"""Exact unweighted measurement selection on a binary linear state space.

A sensor reports a bundle of parity rows, up to any injective recoding.
A target is also a bundle. Rows are nonnegative integer masks with bit j
the coefficient of variable j. The hidden state ranges over the full cube.
Find a smallest subset of sensors determining every target row. A failed
panel produces state differences that any successful panel must detect.
The minimum also applies to the cheapest branch of any exact adaptive tree.
"""

import argparse
import json
from pathlib import Path

from exact_cover import read_json
from stereo_all_views import bits, panel


def reduce_row(row, basis):
    for k in sorted(basis, reverse=True):
        if row >> k & 1:
            row ^= basis[k]
    return row


def add(basis, rows):
    for x in rows:
        while x:
            k = x.bit_length() - 1
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]


def rank(rows):
    pivots = {}
    add(pivots, rows)
    return len(pivots)


def witnesses(basis, targets):
    """Lift free bits that affect a target to vectors in the current kernel."""
    active = 0
    for row in targets:
        active |= reduce_row(row, basis)
    for j in bits(active):
        vector = 1 << j
        for k in sorted(basis):
            if (basis[k] & vector).bit_count() % 2:
                vector |= 1 << k
        yield vector


def validate(bundle, n):
    if type(bundle) is not list or any(
        type(x) is not int or x < 0 or x.bit_length() > n for x in bundle
    ):
        raise ValueError(
            "expected a list of binary row masks within the state dimension"
        )


def solve(data):
    if type(data) is not dict or set(data) - {
        "dimension",
        "known",
        "target",
        "sensors",
    }:
        raise ValueError("expected a linear observation problem")
    n = data.get("dimension")
    known = data.get("known", [])
    goal = data.get("target")
    sensors = data.get("sensors")
    if type(n) is not int or n < 0 or type(sensors) is not list:
        raise ValueError("expected a dimension and sensor list")
    for rows in (known, goal, *sensors):
        validate(rows, n)
    fixed = {}
    add(fixed, known)
    joint = fixed.copy()
    add(joint, goal)
    missing = len(joint) - len(fixed)
    # When only single independent bits are available and we need
    # the entire space, any basis extension is minimum.
    unit = len(joint) == n and all(len(row) <= 1 for row in sensors)
    chosen = 0
    current = fixed.copy()
    if unit:
        for i, bundle in enumerate(sensors):
            size = len(current)
            add(current, bundle)
            if len(current) > size:
                chosen |= 1 << i
            if len(current) == n:
                break
    cuts = set()
    while True:
        changed = False
        for v in witnesses(current, goal):
            constraint = sum(
                1 << i
                for i, bundle in enumerate(sensors)
                if any((v & x).bit_count() % 2 for x in bundle)
            )
            if not constraint:
                return {"feasible": False, "invisible_difference": v}
            if constraint & chosen:
                raise ArithmeticError("invalid separation witness")
            cuts.add(constraint)
            changed = True
        if not changed:
            break
        chosen = panel(cuts)
        current = fixed.copy()
        for i in bits(chosen):
            add(current, sensors[i])
    return {
        "feasible": True,
        "minimum": chosen.bit_count(),
        "selected": list(bits(chosen)),
        "known_rank": len(fixed),
        "unknown_target_bits": missing,
        "remaining_state_bits": n - len(current),
        "separation_constraints": len(cuts),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(read_json(args.input)), indent=2))
