"""Compute the auxiliary cost of the dual of a permutation fixed space.

Enumerate cycle types with their actual multiplicities, plus partial
permutation transcripts at small orders. No molecular inference.
"""

import json
import sys
from collections import Counter, defaultdict
from itertools import pairwise, permutations
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_affine_lift import analyze


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def cycles(n, start=1):
    if not n:
        yield ()
    for k in range(start, n + 1):
        for rest in cycles(n - k, k):
            yield (k, *rest)


def threshold(parts):
    # The lengths are rounded up to even by the single reference sign.
    # Different odd cycles share that sign. If two checks are present,
    # adding them cancels it but cannot replace the longer one by a shorter one.
    costs = [((n - 1) // 2).bit_length() for n in parts if n > 2]
    return min(3, sum(costs))


def minimum_at_gap(n, g):
    return max(0, (n + 1) // 2 - g).bit_length()


def transfer_path(n, g):
    """Split the long cycle one vertex at a time onto untouched pairs."""
    surplus = n - 2 * g
    for j in range(min(g - 1, surplus - 1) + 1):
        yield tuple(sorted((surplus + 2 - j,) + (3,) * j + (2,) * (g - 1 - j)))


def distribution(n):
    costs = Counter()
    gaps = defaultdict(Counter)
    attained = defaultdict(set)
    bounds = {}
    total = first = second = types = 0
    for parts in cycles(n):
        divisor = 1
        for k, count in Counter(parts).items():
            divisor *= k**count * factorial(count)
        mass, rem = divmod(factorial(n), divisor)
        require(rem == 0, parts)
        checks = []
        shift = 0
        for k in parts:
            checks.append((((1 << k) - 1) << shift, 0))
            shift += k
        result = analyze(n, checks)
        cost = threshold(parts)
        require(min(3, result.lower_bound) == cost, (parts, result))
        g = len(parts)
        count = sum(k >= 3 for k in parts)
        chain = 1 + sum((k - 1) // 2 for k in parts)
        lower = max(count + int(max(parts) >= 5), (chain - 1).bit_length())
        upper = sum(((k - 1) // 2).bit_length() for k in parts)
        lower = max(lower, min(4, upper))
        require((result.lower_bound, result.upper_bound) == (lower, upper), parts)
        require(minimum_at_gap(n, g) <= lower <= upper <= (n - g) // 2, parts)
        bounds[parts] = lower, upper
        if lower == upper:
            attained[g].add(lower)
        total += mass
        types += 1
        gaps[len(parts)][cost] += mass
        costs[cost] += mass
        first += mass * (1 << len(parts))
        second += mass * (1 << (2 * len(parts)))
    require(total == factorial(n) and first == (n + 1) * total, n)
    require(6 * second == (n + 3) * (n + 2) * (n + 1) * total, n)
    spectra = {}
    for g in range(1, n + 1):
        low = minimum_at_gap(n, g)
        require(low in attained[g], g)
        if 3 * g + 3 < n:
            continue
        certified = attained[g].copy()
        if n > 2 * g:
            path = list(transfer_path(n, g))
            require(bounds[path[0]] == (low, low), path)
            for before, after in pairwise(path):
                old = list(before)
                old.remove(2)
                old[-1] -= 1
                require(tuple(sorted(old + [3])) == after, (before, after))
            end, ceiling = bounds[path[-1]]
            require(end == ceiling, path)
            # The transfer lemma prevents an upward skip, even if a
            # particular intermediate partition has unequal bounds.
            certified.update(range(low, end + 1))
        require(certified == set(range(low, (n - g) // 2 + 1)), (g, certified))
        spectra[g] = sorted(certified)
    return {
        "cycle_types": types,
        "permutations": total,
        "classes_mean": first // total,
        "classes_variance": second // total - (first // total) ** 2,
        "hidden_cost_capped_at_three": dict(costs),
        "by_gap": {g: dict(c) for g, c in gaps.items()},
        "exact_spectra_at_high_gaps": spectra,
        "minima_by_gap": {g: min(s) for g, s in attained.items()},
    }


def closed(prefix):
    visited = set()
    result = 0
    for j in range(len(prefix)):
        path = set()
        while j < len(prefix) and j not in path and j not in visited:
            path.add(j)
            j = prefix[j]
        result += int(j in path)
        visited.update(path)
    return result


def transcripts(n):
    hist = defaultdict(Counter)
    for perm in permutations(range(n)):
        classes = 1 << closed(perm)
        for p in range(n + 1):
            hist[perm[:p]][classes] += 1
    for prefix, counts in hist.items():
        q = n - len(prefix)
        base = 1 << closed(prefix)
        require(set(counts) == {base << j for j in range(int(q > 0), q + 1)}, prefix)
        require(sum(counts.values()) == factorial(q), prefix)
        require(
            sum(v * w for v, w in counts.items()) == base * factorial(q + 1), prefix
        )
        require(
            6 * sum(v * v * w for v, w in counts.items()) == base**2 * factorial(q + 3),
            prefix,
        )
    return len(hist)


if __name__ == "__main__":
    report = {
        "at_25": distribution(25),
        "small_cycle_types": sum(distribution(n)["cycle_types"] for n in range(1, 15)),
        "transcripts_through_eight": sum(transcripts(n) for n in range(1, 9)),
    }
    print(json.dumps(report, indent=2, sort_keys=True))
