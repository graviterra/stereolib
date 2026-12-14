"""Exhaust the real sign cubes of four examples in When half the readings suffice.

These are unpaired systems. A bit set to one means a negative sign.
Inputs occur first in each row. Only passing predictions are used to
show that the predicted graph lies in the binary span of the solutions.
"""

import json
from collections.abc import Callable
from itertools import combinations
from math import prod

Signs = tuple[int, ...]


def mask(signs: Signs) -> int:
    return sum(1 << i for i, sign in enumerate(signs) if sign == -1)


def span(rows: set[int]) -> set[int]:
    space = {0}
    for x in rows:
        if x not in space:
            space.update({x ^ y for y in space})
    return space


def shared(k: int) -> tuple[Callable[[Signs], bool], Callable[[Signs], Signs]]:
    """The same two inputs drive k majority equations."""

    def passes(row: Signs) -> bool:
        a, b = row[:2]
        return all(
            a + b + row[2 + j] == row[k + 2 + 2 * j] + 2 * row[k + 3 + 2 * j]
            for j in range(k)
        )

    def predict(inputs: Signs) -> Signs:
        a, b = inputs[:2]
        return inputs + tuple(v for x in inputs[2:] for v in (a * b * x, a))

    return passes, predict


def weighted(row: Signs) -> bool:
    return sum(row[:5]) + row[5] + 2 * row[6] == 4 * row[7]


def predict_weighted(inputs: Signs) -> Signs:
    return inputs + (prod(inputs),) * 3


def check(
    width: int,
    m: int,
    passes: Callable[[Signs], bool],
    predict: Callable[[Signs], Signs],
    expected: tuple[int, int, int],
) -> dict[str, int]:
    table = {}
    for x in range(1 << width):
        row = tuple(-1 if x >> i & 1 else 1 for i in range(width))
        if not passes(row):
            continue
        key = mask(row[:m])
        if key in table:
            raise AssertionError("A second solution with the same inputs")
        table[key] = x
    if len(table) != 1 << m:
        raise AssertionError("Missing input")

    prediction = {}
    for key in table:
        inputs = tuple(-1 if key >> j & 1 else 1 for j in range(m))
        proposed = predict(inputs)
        if len(proposed) != width or proposed[:m] != inputs:
            raise AssertionError("Invalid prediction")
        prediction[key] = mask(proposed)

    predicted = set(prediction.values())
    good = {x for x in table if prediction[x] == table[x]}
    if span({table[x] for x in good}) != predicted or (1 << width) - 1 not in predicted:
        raise AssertionError("Predictions must be a linear section including reversal")
    hidden = len(span(set(table.values()))).bit_length() - 1 - m
    errors = set(table) - good
    periods = {u for u in table if all(x ^ u in errors for x in errors)}
    if (1 << m) - 1 not in periods:
        raise AssertionError("Failure set must respect reversal")
    dimension = m - (len(periods).bit_length() - 1)
    reduced = {min(x ^ u for u in periods) for x in errors}
    if (len(good), hidden, dimension) != expected:
        raise AssertionError("Agreement, hidden rank or essential input count changed")
    if len(reduced) == 6:
        # Test all even dependencies in the quotient by the full period space.
        dependencies = []
        for size in (2, 4, 6):
            for subset in combinations(reduced, size):
                total = 0
                for x in subset:
                    total ^= x
                if total in periods:
                    dependencies.append(size)
        if dependencies != [6]:
            raise AssertionError("Expected a six-point affine circuit")

    return {
        "signings_checked": 1 << width,
        "solutions": len(table),
        "successful_predictions": len(good),
        "hidden_dimensions": hidden,
        "essential_bits": dimension,
        "distinct_errors_after_periods": len(reduced),
    }


def main() -> None:
    reports = {
        f"shared_{k}": check(2 + 3 * k, k + 2, *shared(k), (2 ** (k + 1) + 2, k, k + 1))
        for k in (1, 2, 3)
    }
    reports["weighted"] = check(8, 5, weighted, predict_weighted, (20, 2, 4))
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
