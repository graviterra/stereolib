"""Check shared product counters, exact fiber weights and linked filters."""

import json
import sys
from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_shared_products import EqualProducts


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def cube(n):
    return product((1, -1), repeat=n)


def wanted(blocks, visible):
    return (
        len(
            {
                prod(visible[abs(j) - 1] if j > 0 else -visible[-j - 1] for j in block)
                for block in blocks
            }
        )
        == 1
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def verify(model):
    """Group hidden vectors by actual matrix image, then check every input."""
    n = model.visible
    rows = model.equations()
    require(all(len(row) == 1 + n + model.hidden for row in rows), model)
    images = {}
    for hidden in cube(model.hidden):
        key = tuple(dot(row[1 + n :], hidden) for row in rows)
        images.setdefault(key, []).append(hidden)
    for values in images.values():
        for word in values:
            require(model.multiplicity(word) == len(values), (model, word))
    counts = {}
    for visible in cube(n):
        key = tuple(-dot(row[: 1 + n], (1, *visible)) for row in rows)
        found = images.get(key, [])
        require(bool(found) == wanted(model.blocks, visible), (model, visible, found))
        canonical = model.witness(visible)
        require(canonical in found if found else canonical is None, (model, visible))
        if found:
            require(not model.unique or len(found) == 1, model)
            require(sum(map(model.weight, found)) == 1, (model, visible))
        counts[visible] = len(found)
    return counts


def varying():
    domains = inputs = assignments = 0
    for sizes in combinations_with_replacement(range(1, 10), 3):
        blocks = tuple(
            tuple(
                (-1 if (i + j) % 4 == 1 else 1) * (1 + (j + 2 * i) % 6)
                for j in range(size)
            )
            for i, size in enumerate(sizes)
        )
        for unique in (False, True):
            m = EqualProducts(6, blocks, unique)
            verify(m)
            domains += 1
            inputs += 1 << m.visible
            assignments += 1 << (m.visible + m.hidden)
    return {
        "systems": domains,
        "visible_cases": inputs,
        "joint_cube_volume": assignments,
    }


def linked():
    layouts = (
        ((1, 2), (3, 4, 5), (6, 7, 8)),
        ((1, -3), (2, 6, -8), (-4, 5, 7)),
        ((1, -4, -8), (3, 5, 7), (2, 6)),
    )
    models = [EqualProducts(8, b) for b in layouts]
    matrices = [model.equations() for model in models]
    local = [verify(model) for model in models]
    summary = {}
    for size in (1, 2, 3):
        amounts = Counter()
        for x in cube(8):
            count = 0
            corrected = 0
            candidates = [
                [
                    h
                    for h in cube(m.hidden)
                    if all(dot(row, (1, *x, *h)) == 0 for row in rows)
                ]
                for m, rows in zip(models[:size], matrices[:size], strict=True)
            ]
            for witnesses in product(*candidates):
                corrected += prod(
                    m.weight(h) for m, h in zip(models[:size], witnesses, strict=True)
                )
                count += 1
            require(count == prod(table[x] for table in local[:size]), x)
            require(corrected == int(all(wanted(b, x) for b in layouts[:size])), x)
            amounts[count] += 1
        summary[size] = {
            "by_multiplicity": dict(amounts),
            "corrected": 256 - amounts[0],
            "uncorrected": sum(v * k for k, v in amounts.items()),
        }
    return summary


def large():
    sizes = (31, 32, 63, 64, 127, 128)
    blocks = []
    offset = 0
    for n in sizes:
        blocks.append(tuple(range(offset + 1, offset + n + 1)))
        offset += n
    result = {}
    for unique in (False, True):
        model = EqualProducts(offset, tuple(blocks), unique)
        x = [1] * offset
        for i, block in enumerate(blocks):
            for j in block[: 2 * (len(block) // 4)]:
                x[j - 1] = -1
        h = model.witness(x)
        require(all(dot(row, (1, *x, *h)) == 0 for row in model.equations()), model)
        x[0] *= -1
        require(model.witness(x) is None, model)
        result["unique" if unique else "shared"] = {
            "visible": offset,
            "hidden": model.hidden,
            "multiplicity": model.multiplicity(h),
        }
    return result


if __name__ == "__main__":
    for bad in [(), ((1,),), ((1,), ()), ((1,), (0,)), ((1,), (-4,)), ((True,), (1,))]:
        try:
            EqualProducts(3, bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    print(
        json.dumps(
            {"varying": varying(), "linked": linked(), "large": large()},
            indent=2,
            sort_keys=True,
        )
    )
