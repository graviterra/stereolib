"""Test integer coefficients for a minimal lift of equal triple products.

Each --block gives three visible coefficients. The first two define a graph
edge. --compress uses a zero endpoint wherever condition (T2a) permits it.
The question is whether *some* k hidden coefficients can complete this
single scalar affine equation. An undecided answer carries no implication.
"""

import argparse
import json
from itertools import combinations, product
from math import comb, gcd, prod


def _compressed(block):
    for a, b in combinations(block, 2):
        for w in block:
            if 2 * w in (a + b, abs(a - b)):
                return 0, 2 * w
    return None


def _components(edges):
    adjacent = {}
    for a, b in edges:
        adjacent.setdefault(a, []).append(b)
        adjacent.setdefault(b, []).append(a)
    unseen = set(adjacent)
    parts = []
    while unseen:
        stack = [unseen.pop()]
        vertices = []
        degree_sum = 0
        while stack:
            v = stack.pop()
            vertices.append(v)
            degree_sum += len(adjacent[v])
            for w in adjacent[v]:
                if w in unseen:
                    unseen.remove(w)
                    stack.append(w)
        parts.append((sorted(vertices), degree_sum // 2))
    return sorted(parts)


def _short_zeros(vertices, c):
    # Retain one signing per support. Cap the estimated enumeration cost.
    size = 0
    for j in range(1, 2 * c + 1):
        size += comb(len(vertices), j) * 2 ** (j - 1)
        if size > 750_000:
            return None
    witnesses = []
    for j in range(3, 2 * c + 1):
        for v in combinations(vertices, j):
            for tail in product((-1, 1), repeat=j - 1):
                terms = [v[0], *(a * s for a, s in zip(v[1:], tail, strict=True))]
                if sum(terms) == 0:
                    witnesses.append(terms)
                    break
    return witnesses


def _hit(supports, allowed, budget):
    # Fix at most one root in each positive tree, leaving one tree free.
    if not supports:
        return []
    if not budget:
        return None
    for v in supports[0]:
        if v not in allowed:
            continue
        others = {w: i for w, i in allowed.items() if i != allowed[v]}
        rest = _hit([s for s in supports if v not in s], others, budget - 1)
        if rest is not None:
            return [v, *rest]
    return None


def _peel(weights):
    # Subtract the anchor digit from every digit. Any removed variable is
    # forced to that anchor's value and no longer enters the equation.
    core = list(weights)
    while core:
        # When all weights have the same sign a nonzero dependence must
        # use both positive and negative digits, narrowing the range.
        limit = 4 if min(core) > 0 or max(core) < 0 else 5
        mass = sum(map(abs, core))
        common = gcd(*core)
        prefix = [0]
        for b in core:
            prefix.append(gcd(prefix[-1], b))
        suffix = 0
        remove = set()
        for i in reversed(range(len(core))):
            b = core[i]
            if (
                abs(b) > limit * (mass - abs(b))
                or gcd(prefix[i], suffix) > limit * common
            ):
                remove.add(i)
            suffix = gcd(suffix, b)
        if not remove:
            break
        core = [b for i, b in enumerate(core) if i not in remove]
    return core


def _sums(weights, digits):
    return (
        sum(a * b for a, b in zip(weights, v, strict=True))
        for v in product(digits, repeat=len(weights))
        if any(v)
    )


def _relation(core):
    cut = len(core) // 2
    for anchor in range(6):
        digits = range(-anchor, 6 - anchor)
        left = set(_sums(core[:cut], digits))
        if 0 in left:
            return True
        if any(s == 0 or -s in left for s in _sums(core[cut:], digits)):
            return True
    return False


def _uniform(blocks, constant):
    weights = [abs(r[0]) if prod(r) > 0 else -abs(r[0]) for r in blocks]
    if constant or sum(weights):
        return {"result": "impossible", "reason": "unbalanced"}
    ordered = sorted(weights, key=abs)
    core = _peel(ordered[:-1])
    if len(core) > 12:
        return {"result": "undecided", "reason": "digit limit", "core": len(core)}
    if core and _relation(core):
        return {"result": "impossible", "reason": "nonconstant digits"}
    return {
        "result": "exact",
        "reason": "constant digits only",
        "hidden_rhs": [2 * b for b in weights],
        "core": len(core),
    }


def classify(blocks, *, constant=0, compress=False):
    """Return a sufficient certificate or 'undecided'. Inputs are integers."""
    rows = [tuple(row) for row in blocks]
    if len(rows) < 3 or any(len(r) != 3 for r in rows):
        raise ValueError("expected at least three disjoint triples")
    if type(constant) is not int or any(type(x) is not int for r in rows for x in r):
        raise ValueError("coefficients must be integers")
    magnitudes = [tuple(map(abs, r)) for r in rows]
    if any(0 in r for r in magnitudes):
        return {"result": "impossible", "reason": "zero visible coefficient"}
    if all(a == b == c for a, b, c in magnitudes):
        return _uniform(rows, constant)
    shortcuts = [_compressed(r) for r in magnitudes]
    edges = [
        alt if compress and alt else (abs(a - b), a + b)
        for (a, b, _), alt in zip(magnitudes, shortcuts, strict=True)
    ]
    parts = _components(edges)
    c = sum(0 not in vs for vs, _ in parts)
    details = {"edges": edges, "positive_components": c}
    if len(parts) > 1 and any(m >= len(vs) for vs, m in parts):
        reason = "proper cycle"
    elif c <= 1:
        reason = "connected or one positive tree"
    elif c == 2 and any(0 not in vs and m == 1 for vs, m in parts):
        reason = "one outside triple"
    elif c == 2 and len(parts) == 2:
        reason = "two positive trees"
    elif len(rows) <= 6 or shortcuts.count(None) <= 5:
        reason = "small exceptional set"
    else:
        vertices = sorted({x for e in edges for x in e} - {0})
        witnesses = _short_zeros(vertices, c)
        if witnesses is None:
            return {"result": "undecided", "reason": "search limit", **details}
        supports = [tuple(map(abs, w)) for w in witnesses]
        allowed = {v: i for i, (vs, _) in enumerate(parts) if 0 not in vs for v in vs}
        roots = _hit(supports, allowed, c - 1)
        details["short_supports"] = len(supports)
        if witnesses:
            details["signed_zero"] = witnesses[0]
        if roots is None:
            return {"result": "undecided", "reason": "short relations", **details}
        details["roots"] = roots
        reason = "roots hit all short relations" if roots else "no short relation"
    return {"result": "impossible", "reason": reason, **details}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--block", action="append", type=int, nargs=3, required=True)
    parser.add_argument("--constant", type=int, default=0)
    parser.add_argument("--compress", action="store_true")
    args = parser.parse_args()
    try:
        result = classify(args.block, constant=args.constant, compress=args.compress)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
