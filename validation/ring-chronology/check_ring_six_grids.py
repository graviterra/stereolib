"""Six labels, at least two secondary links with the mate-pair forms.

Each active secondary link gives an independent relative sign. At one
phase enumerate the two pinned zeros per relative word, constrained by
the binary gauges and the odd normal. Glue the resulting linear rows on
shared columns. Every resulting forced zero on *any* choice of ratios
must have a legal ratio pattern, without exceeding its multiplicity.
"""

import json
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from check_ring_remote_masks import PHASES, charge
from ring_sign_basis import SIGNS, impose, self_test, variables


def dot(x, y):
    return (x & y).bit_count() % 2


def character(h, i):
    return (-1) ** dot(h, i)


def add_rows(forms, scale, rows):
    for row in rows:
        expression = sum(a * x for a, x in zip(row, forms, strict=True))
        if expression:
            updated = impose(forms, scale, expression)
            if updated is None:
                return None
            forms, scale = updated
    return forms, scale


def local_count(forms, extra):
    """All orientations, including both signs of the root and of z."""
    terms = list(forms[:6]) + [forms[-1]]
    for k, (i, changed) in enumerate(extra):
        term = forms[6 + k] if changed else forms[-1]
        if abs(term) == abs(forms[i]):
            return False
        terms.append(term)
    sums = [0]
    for term in terms:
        sums = [x + term for x in sums] + [x - term for x in sums]
    return sums.count(0) == 4 * 2 ** len(extra)


@cache
def grids(b, extra):
    """extra lists changed secondaries first, then unchanged permanent ones."""
    changed_count = sum(t for _, t in extra)
    if not b or any(t != (j < changed_count) for j, (_, t) in enumerate(extra)):
        raise ValueError("Expected a nonzero charge and sorted secondaries")
    words = list(product(SIGNS, repeat=len(extra)))
    results = set()

    def visit(step, forms, scale, rows, fixed):
        if step == len(words):
            if local_count(forms, extra):
                results.add(rows)
            return
        e = words[step]
        parity = e[:changed_count].count(-1) % 2
        gauges = [h for h in range(8) if dot(h, b) == parity]

        def row(h, z):
            primary = tuple(character(h, i) for i in range(6))
            secondary = tuple(primary[i] * e[k] for k, (i, _) in enumerate(extra))
            offset = sum(
                s * t for s, t in zip(secondary[changed_count:], fixed, strict=True)
            )
            return primary + secondary[:changed_count] + (z + offset,)

        for plus in gauges if step else (0,):
            for minus in gauges:
                if plus == minus:
                    continue
                pair = row(plus, 1), row(minus, -1)
                child = add_rows(forms, scale, pair)
                if child:
                    visit(step + 1, *child, rows + pair, fixed)

    for fixed in product(SIGNS, repeat=len(extra) - changed_count):
        visit(0, variables(7 + changed_count), 1, (), fixed)
    return sorted(results)


def profiles():
    """One per occupied pair, up to exchanges preserving the root."""
    for size in (2, 3):
        for labels in combinations(range(6), size):
            if len({i // 2 for i in labels}) < size:
                continue
            for permanent in product((0, 1), repeat=size):
                cfg = tuple(zip(labels, permanent, strict=True))
                if any(i >= 2 and i % 2 for i in labels):
                    continue
                swapped = tuple(sorted((i if i < 2 else 6 - i, t) for i, t in cfg))
                if cfg <= swapped:
                    yield cfg


def columns(cfg):
    """Two primary columns per label, one per changed secondary, then c."""
    second = {i: 12 + k for k, (i, _) in enumerate(cfg)}
    c = 12 + len(cfg)

    def pair(i):
        return 3 << (i & ~1)

    # Each entry gives (ratio form, value at zero, value at one).
    # Column None means a vanished term.
    links = [
        (1 << i ^ (pair(i) if i in second else 0), 2 * i, 2 * i + 1) for i in range(6)
    ]
    links += [(pair(i), c if fixed else None, second[i]) for i, fixed in cfg]
    tasks = {}
    for p in PHASES:
        if not charge(p):
            continue
        active = [(i, dot(p, pair(i))) for i, t in cfg if t or dot(p, pair(i))]
        extra = tuple(sorted(active, key=lambda entry: -entry[1]))
        ids = tuple(j + dot(p, mask) for mask, j, _ in links[:6])
        ids += tuple(second[i] for i, t in extra if t) + (c,)
        tasks[p] = (extra, ids, grids(charge(p), extra))
    return links, tasks, c


def disjoint(forms, cfg):
    """Nonzero scores with disjoint spectra for different ratios at a label."""
    for i in range(6):
        if abs(forms[2 * i]) == abs(forms[2 * i + 1]):
            return False
    for k, (i, t) in enumerate(cfg):
        u, v = forms[-1] * t, forms[12 + k]
        if abs(u) == abs(v):
            return False
        seen = set()
        for a, b in product(forms[2 * i : 2 * i + 2], (u, v)):
            scores = {abs(a + b), abs(a - b)}
            if 0 in scores or not scores.isdisjoint(seen):
                return False
            seen.update(scores)
    return True


def forced_counts(forms, links):
    """Meet in the middle. Fix z=-1, count both endpoint pins."""

    def partial(indices, initial):
        entries = [(initial, 0)]
        for i in indices:
            _, j, k = links[i]
            a, b = (0 if j is None else forms[j]), forms[k]
            options = ((a, 0), (-a, 0), (b, 1 << i), (-b, 1 << i))
            entries = [(x + y, r | s) for x, r in entries for y, s in options]
        result = defaultdict(list)
        for x, r in entries:
            result[x].append(r)
        return result

    left = partial(range(0, len(links), 2), 0)
    right = partial(range(1, len(links), 2), -forms[-1])
    counts = Counter()
    for x in left.keys() & right.keys():
        for a, b in product(left[x], right[x]):
            counts[a | b] += 1
    return counts


def schedule(tasks, c):
    """Join rows with many common columns first. This only affects runtime."""
    todo = set(tasks)
    known = set()
    order = []

    def key(p):
        extra, ids, options = tasks[p]
        if not known:
            return (len(options) * 4 ** (3 - len(extra)), p)
        return (
            2 * (len(set(ids) - known) - len(extra)) + (charge(p) == 1),
            len(options),
            p,
        )

    while todo:
        p = min(todo, key=key)
        ids = tasks[p][1]
        order.append((p, tuple(i for i in ids if i in known and i != c)))
        known.update(ids)
        todo.remove(p)
    return order


def solve(cfg):
    links, tasks, c = columns(cfg)
    allowed = {
        sum(dot(p, mask) << i for i, (mask, _, _) in enumerate(links)) for p in PHASES
    }
    if len(allowed) != 32:
        raise AssertionError("Phase map is not injective")
    for p, (_, _, options) in tasks.items():
        if not options:
            return {"empty_phase": p}
    order = schedule(tasks, c)
    visits = Counter()

    def options(step):
        p, shared = order[step]
        _, ids, choices = tasks[p]
        for rows in choices:
            for signs in product(SIGNS, repeat=len(shared)):
                offsets = dict(zip(shared, signs, strict=True))

                def embed(row, offsets=offsets):
                    expanded = [0] * (c + 1)
                    for j, x in zip(ids, row, strict=True):
                        expanded[j] = x * offsets.get(j, 1)
                    return tuple(expanded)

                yield tuple(map(embed, rows))

    @cache
    def choices(step):
        return list(options(step))

    def visit(step, forms, scale):
        visits[step] += 1
        if step == len(order):
            return True
        seen = set()
        for rows in choices(step):
            result = add_rows(forms, scale, rows)
            if not result:
                continue
            updated, pivot = result
            if updated == forms:
                # All later extensions of this space include these zeros.
                # Other options can only impose further restrictions.
                return visit(step + 1, forms, scale)
            if result in seen:
                continue
            seen.add(result)
            if not disjoint(updated, cfg):
                continue
            counts = forced_counts(updated, links)
            if any(
                r not in allowed or n > 2 ** (len(cfg) + 1) for r, n in counts.items()
            ):
                continue
            if visit(step + 1, updated, pivot):
                return True
        return False

    if visit(0, variables(c + 1), 1):
        raise AssertionError(f"Unexcluded profile {cfg}")
    return {
        "nodes": sum(visits.values()),
        "deepest": max(visits),
        "phases": [p for p, _ in order[: max(visits) + 1]],
    }


def main():
    self_test()
    # Group any remaining terms at fixed relative signs. One odd pair
    # contains the two selected secondaries. Charge 2 makes both change.
    for i in (0, 2):
        if grids(2, ((i, 1), (i + 1, 1))):
            raise AssertionError("Unexpected grid with two extras in one pair")
    if not grids(6, ((2, 1), (5, 1))):
        raise AssertionError("Positive local control unexpectedly rejected")
    results = [dict(profile=cfg, **solve(cfg), survivors=0) for cfg in profiles()]
    if len(results) != 23:
        raise AssertionError("Missing profile")
    print(json.dumps({"within_pair": 2, "profiles": results}, indent=2))


if __name__ == "__main__":
    main()
