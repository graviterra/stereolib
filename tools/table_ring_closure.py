"""Direct signed closure on an explicit, possibly nonaffine, E/Z table.

Accept a JSON object containing a nonempty list "words" of distinct strings
over ZE (or 01). The first site is at the left. Each returned lift is unique
up to global sign. A failed bounded search gives no impossibility result.
"""

import argparse
import json
from collections import deque
from itertools import product
from math import gcd, lcm
from pathlib import Path
from random import Random

from affine_ring_closure import for_json, pack

# Each list gives positions for the two bits at each site, then a helper.
FORMATS = {1: (0, 1, 2), 2: (0, 1, 2, 4, 3), 3: (0, 5, 1, 3, 2, 4, 6)}


class NoCertificate(ValueError):
    """No direct certificate was found within the configured search."""


def _transitions(size, step):
    order = FORMATS[size]

    def reading(x):
        return sum(
            (((x >> a) ^ (x >> b)) & 1) << i
            for i, (a, b) in enumerate(zip(order[:-1:2], order[1::2], strict=True))
        )

    entries = {}
    # Match the representatives in ContactBranch.lean.
    candidates = range(1 << len(order))
    for x in candidates if size == 3 else reversed(candidates):
        y = (x + step) % 133 if size == 3 else x + step
        if y < 1 << len(order):
            entries[reading(x), reading(y)] = x, y
    if len(entries) != 4**size:
        raise ArithmeticError("incomplete transition table")
    return entries


SHIFT = {1: 1, 2: 9, 3: 43}
TABLES = {s: _transitions(s, d) for s, d in SHIFT.items()}


def _equation(width, anchor, terms, rhs=0):
    """Convert an affine constraint on normalized bits to homogeneous signs."""
    row = [0] * width
    for i, v in terms:
        row[i] += v
    row[anchor] += 2 * rhs - sum(row)
    return row


def _branch(words):
    """One site chooses a branch. The other first arms select its member."""
    n = len(words[0])
    r = len(words)
    j = next((i for i in range(n) if 0 < sum(w[i] for w in words) < r), 0)
    order = sorted(range(r), key=lambda z: words[z][j])
    a = sum(1 - words[z][j] for z in order)
    if a < r - a:
        order.reverse()
        a = r - a
    header = 2 * j + 1
    g = 2 * j
    positions = [2 * i for i in range(n) if i != j]
    samples = [[0] * (2 * n) for _ in words]
    rows = []
    flip = words[order[0]][j]
    if r == 1:
        rows.append(_equation(2 * n, g, [(header, 1)]))
    else:
        for z in order[a:]:
            samples[z][header] = 1
    used = 0
    if r >= 3:
        first = positions[:a]
        other = positions[a : r - 1]
        used = r - 1
        for i, z in zip(first, order[:a], strict=True):
            samples[z][i] = 1
            samples[order[a]][i] = 1
        for i, z in zip(other, order[a + 1 :], strict=True):
            samples[z][i] = 1
        terms = [(i, 1) for i in first] + [(i, a) for i in other] + [(header, 1 - a)]
        rows.append(_equation(2 * n, g, terms, 1))
    for i in positions[used:]:
        rows.append(_equation(2 * n, g, [(i, 1)]))
    for i in positions:
        values = []
        for z in order:
            samples[z][i + 1] = samples[z][i] ^ words[z][i // 2]
            values.append(samples[z][i + 1])
        if r <= 2:
            rows.append(
                _equation(
                    2 * n, g, [(i + 1, 1), (header, values[0] - values[-1])], values[0]
                )
            )
        else:
            c = values[a] - sum(values[:a])
            terms = [(idx, v) for idx, v in zip(first, values[:a], strict=True)]
            terms.extend(
                (idx, v - c) for idx, v in zip(other, values[a + 1 :], strict=True)
            )
            rows.append(_equation(2 * n, g, [*terms, (header, c), (i + 1, -1)]))
    if flip:
        for sample in samples:
            sample[header] ^= 1
        for row in rows:
            row[header] *= -1
    return rows, samples, {"method": "branch", "branch_site": j}


def _cover(words):
    """Minimum vertex cover of the minority incidences by alternating paths."""
    n = len(words[0])
    r = len(words)
    majority = [int(sum(column) > r // 2) for column in zip(*words, strict=True)]
    edges = [[i for i in range(n) if w[i] != majority[i]] for w in words]
    match = {}
    while True:
        roots = set(range(r)) - set(match.values())
        queue = deque(sorted(roots))
        parent = {}
        while queue:
            u = queue.popleft()
            end = None
            for i in edges[u]:
                if i in parent:
                    continue
                parent[i] = u
                if i not in match:
                    end = i
                    break
                queue.append(match[i])
            if end is not None:
                inverse = {v: i for i, v in match.items()}
                while end is not None:
                    u = parent[end]
                    match[end] = u
                    end = inverse.get(u)
                break
        else:
            return (
                sorted(set(match.values()) - {match[i] for i in parent}),
                sorted(parent),
                majority,
            )


def _digits(active, extra, size):
    order = FORMATS[size]
    positions = [k for i in active for k in (2 * i, 2 * i + 1)] + [extra]
    return list(zip(positions, order, strict=True))


def _cluster(words):
    """Store two rows per indicator, using constant positions in the cluster."""
    r, n = len(words), len(words[0])
    exc, active, majority = _cover(words)
    active_set, exc_set = set(active), set(exc)
    fixed = [i for i in range(n) if i not in active_set]
    ordinary = [z for z in range(r) if z not in exc_set]
    groups = [ordinary[i : i + 2] for i in range(0, len(ordinary), 2)] + [
        [z] for z in exc
    ]
    # Use the shorter of the pair and chained triple implementations.
    s = len(active)
    use_three = (s + 2) // 3 + 1 < (s + 1) // 2
    block = 3 if use_three else 2
    blocks = [active[i : i + block] for i in range(0, s, block)]
    if len(fixed) < 3 + len(groups) + len(blocks) + int(use_three):
        return None
    free = iter(2 * i for i in fixed)
    g = next(free)
    indicators = [next(free) for _ in groups]
    b, bc = next(free), next(free)
    samples = [[0] * (2 * n) for _ in words]
    rows = [_equation(2 * n, g, [(i, 1) for i in indicators], 1)]
    rows.append(
        _equation(
            2 * n,
            g,
            [(b, 1), (bc, 1)]
            + [
                (i, -1)
                for i, group in zip(indicators, groups, strict=True)
                if len(group) == 2
            ],
        )
    )
    for i, group in zip(indicators, groups, strict=True):
        for pos, z in enumerate(group):
            samples[z][i] = 1
            samples[z][b] = pos
            samples[z][bc] = len(group) - 1 - pos
    m = s // 3 if use_three else 0
    carries = [0] * len(groups)
    joint = []
    for j, sites in enumerate(blocks):
        size = len(sites)
        digits = _digits(sites, next(free), size)
        weight = 133**j * 47 ** (m - j) if size == 3 else 1
        terms = [(i, weight << place) for i, place in digits]
        terms.append((b, -weight * SHIFT[size]))
        for pos, (i, group) in enumerate(zip(indicators, groups, strict=True)):
            u, v = (
                sum(words[z][a] << h for h, a in enumerate(sites))
                for z in (group[0], group[-1])
            )
            if size == 3 and carries[pos]:
                y, x = TABLES[size][v, u]
            else:
                x, y = TABLES[size][u, v]
            if size == 3:
                carries[pos] = int(y < x)
            for z, value in zip(group, (x, y)):
                for arm, place in digits:
                    samples[z][arm] = (value >> place) & 1
            terms.append((i, -weight * x))
        if size == 3:
            joint.extend(terms)
        else:
            rows.append(_equation(2 * n, g, terms))
    if use_three:
        last = next(free)
        for group, carry in zip(groups, carries, strict=True):
            if len(group) == 2:
                samples[group[1]][last] = carry
        rows.append(_equation(2 * n, g, [*joint, (last, 47 * 133**m)]))
    for arm in free:
        rows.append(_equation(2 * n, g, [(arm, 1)]))
    indicator = {group[0]: i for group, i in zip(groups, indicators, strict=True)}
    for i in fixed:
        a = 2 * i
        v = majority[i]
        terms = [(a + 1, 1), (a, 2 * v - 1)]
        for z, sample in enumerate(samples):
            sample[a + 1] = sample[a] ^ words[z][i]
        for z in exc:
            diff = samples[z][a + 1] - (samples[z][a] ^ v)
            terms.append((indicator[z], -diff))
        rows.append(_equation(2 * n, g, terms, v))
    return (
        rows,
        samples,
        {
            "method": "cluster",
            "exception_rows": exc,
            "active_sites": active,
            "chained_triples": m,
        },
    )


def _annihilator(signs):
    """Primitive integer equations expressing other arms in terms of pivots."""
    basis = {}
    width = len(signs[0])
    for source in signs:
        row = list(source)
        for j, prev in basis.items():
            if row[j]:
                row = [prev[j] * a - row[j] * b for a, b in zip(row, prev, strict=True)]
                scale = gcd(*row)
                if scale > 1:
                    row = [v // scale for v in row]
        if not any(row):
            return None
        j = next(i for i, x in enumerate(row) if x)
        for h, prev in basis.items():
            if prev[j]:
                reduced = [
                    row[j] * a - prev[j] * b for a, b in zip(prev, row, strict=True)
                ]
                scale = gcd(*reduced)
                basis[h] = [v // scale for v in reduced]
        basis[j] = row

    scale = lcm(*(r[j] for j, r in basis.items()))
    rows = []
    tests = []
    for i in range(width):
        if i in basis:
            continue
        row = [0] * width
        row[i] = scale
        for j, prev in basis.items():
            row[j] = -prev[i] * (scale // prev[j])
        factor = gcd(*row)
        row = [v // factor for v in row]
        rows.append(row)
        tests.append((row[i], [row[j] for j in basis]))
    return rows, list(basis), tests


def _isolates(signs):
    system = _annihilator(signs)
    if system is None:
        return None
    rows, pivots, tests = system
    # Complement symmetry fixes the first pivot to +1.
    expected = {tuple(row[j] * row[pivots[0]] for j in pivots) for row in signs}
    for rest in product((-1, 1), repeat=len(pivots) - 1):
        point = (1, *rest)
        if point not in expected and all(
            abs(sum(a * s for a, s in zip(line, point, strict=True))) == d
            for d, line in tests
        ):
            return None
    return rows


def _search(words, trials):
    rng = Random(1709)
    for attempt in range(1, trials + 1):
        samples = []
        for w in words:
            y = []
            for x in w:
                bit = rng.randrange(2)
                y.extend((bit, bit ^ x))
            samples.append(y)
        rows = _isolates([[1 - 2 * b for b in sample] for sample in samples])
        if rows is not None:
            return rows, samples, {"method": "span", "attempt": attempt}
    raise NoCertificate("no isolating sign span found within the trial limit")


def compile_table(data, *, trials=16, search_bits=16, max_sites=None):
    """Construct a certificate. Only the final randomized search is bounded."""
    raw = (
        data.get("words") if isinstance(data, dict) and set(data) == {"words"} else None
    )
    if (
        not isinstance(raw, list)
        or not raw
        or not isinstance(raw[0], str)
        or len(raw[0]) < 2
    ):
        raise ValueError("expected a nonempty word list on at least two sites")
    n = len(raw[0])
    if max_sites is not None and n > max_sites:
        raise ValueError("input exceeds site limit")
    if any(
        not isinstance(w, str)
        or len(w) != n
        or not (set(w) <= set("01") or set(w) <= set("ZE"))
        for w in raw
    ):
        raise ValueError("expected equal-width strings over 01 or ZE")
    words = [tuple(int(ch in "E1") for ch in w) for w in raw]
    r = len(words)
    if len(set(words)) != r:
        raise ValueError("duplicate reading")
    if any(type(v) is not int or v < 0 for v in (trials, search_bits)):
        raise ValueError("invalid search limits")
    if r > 2 * n:
        raise NoCertificate("table exceeds the capacity of the available methods")
    if r <= n:
        result = _branch(words)
    else:
        result = _cluster(words)
        if result is None:
            if r > search_bits:
                raise NoCertificate(
                    "cluster construction did not fit and table exceeds span search limit"
                )
            result = _search(words, trials)
    rows, samples, plan = result
    coeffs = pack(rows, 2 * n)
    models = {}
    for word, sample in zip(words, samples, strict=True):
        signs = [1 - 2 * v for v in sample]
        pairs = list(zip(signs[::2], signs[1::2], strict=True))
        if tuple(int(s != t) for s, t in pairs) != word or sum(
            a * s + b * t for (a, b), (s, t) in zip(coeffs, pairs, strict=True)
        ):
            raise ArithmeticError("invalid signing")
        models["".join("ZE"[x] for x in word)] = pairs
    return {
        **plan,
        "sites": n,
        "equations": len(rows),
        "coefficients": coeffs,
        "lifts": models,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--trials", type=int, default=16, help="sign span attempts")
    parser.add_argument(
        "--search-bits",
        type=int,
        default=16,
        help="maximum rows for exponential span search",
    )
    parser.add_argument("--large", action="store_true", help="lift 512-site limit")
    args = parser.parse_args()
    try:
        result = compile_table(
            json.loads(args.input.read_text(encoding="utf-8")),
            trials=args.trials,
            search_bits=args.search_bits,
            max_sites=None if args.large else 512,
        )
        print(json.dumps(for_json(result), indent=2))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
