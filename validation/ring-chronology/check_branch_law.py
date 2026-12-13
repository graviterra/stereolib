"""Audit the branch comparator by direct enumeration of ordered iid draws.

The small-population oracle minimizes whole tuples under every common swap
and compares their exact orbit probabilities. A second oracle enumerates
subsets of signed equations, independent of either shortest-path search.
Only the standard library and the repository's comparator are required.
"""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import stereo_branch_law
from stereo_branch_law import _circuit, compare


def _swap(word, positions):
    return "".join(
        str(1 - int(c)) if c != "-" and i in positions else c
        for i, c in enumerate(word)
    )


def _actions(width):
    return [
        tuple(i for i, bit in enumerate(bits) if bit)
        for bits in product((0, 1), repeat=width)
    ]


def _law(table, actions, order):
    """One canonical image per ordered tuple, allowing repeated words."""
    transformed = {w: tuple(_swap(w, a) for a in actions) for w in table}
    result = Counter()
    for draws in product(table, repeat=order):
        orbit = min(zip(*(transformed[w] for w in draws), strict=True))
        result[orbit] += prod(table[w] for w in draws)
    total = sum(table.values()) ** order
    assert result.total() == total
    return {key: Fraction(count, total) for key, count in result.items()}


def _read(word, factor):
    if [i for i, c in enumerate(word) if c != "-"] != factor["active"]:
        return 0
    return prod(-1 if word[i] == "1" else 1 for i in factor["parity"])


def _expectation(table, factors):
    total = sum(table.values())
    return prod(
        Fraction(sum(n * _read(w, factor) for w, n in table.items()), total)
        for factor in factors
    )


def _certificate(left, right, result, actions):
    factors = result["certificate"]
    assert len(factors) == result["first_difference"] and result["swaps"] is None
    width = len(next(iter(left)))
    for f in factors:
        for positions in (f["active"], f["parity"]):
            assert all(type(i) is int and 0 <= i < width for i in positions)
            assert positions == sorted(set(positions))
        assert set(f["parity"]) <= set(f["active"])
    # Each factor has one common transformation sign for every matching word.
    # Check that behavior on all partial words, including zero-valued ones.
    domain = ["".join(w) for w in product("-01", repeat=width)]
    for action in actions:
        sign = 1
        for factor in factors:
            change = (-1) ** len(set(action) & set(factor["parity"]))
            assert all(
                _read(_swap(w, action), factor) == change * _read(w, factor)
                for w in domain
            )
            sign *= change
        assert sign == 1
    assert _expectation(left, factors) != _expectation(right, factors)


def _check(left, right):
    width = len(next(iter(left)))
    actions = _actions(width)
    result = compare(left, right)
    matches = {
        action
        for action in actions
        if {_swap(w, action): c * sum(right.values()) for w, c in left.items()}
        == {w: c * sum(left.values()) for w, c in right.items()}
    }
    if matches:
        assert result["first_difference"] is None and result["certificate"] == []
        assert tuple(result["swaps"]) in matches
        return None
    # These fixtures have width at most four. Search in increasing order
    # independently of the reported first difference.
    for order in range(1, width + 2):
        if _law(left, actions, order) != _law(right, actions, order):
            assert result["first_difference"] == order, (left, right, result)
            _certificate(left, right, result, actions)
            return order
    raise AssertionError((left, right, result))


def _random_cases():
    rng = Random(130579)

    def sample(domain):
        return {w: rng.randint(1, 9) for w in rng.sample(domain, min(4, len(domain)))}

    for width in range(1, 5):
        domain = ["".join(w) for w in product("-01", repeat=width)]
        actions = _actions(width)
        for _ in range(10):
            left = sample(domain)
            yield left, sample(domain)
            common = rng.choice(actions)
            yield left, {_swap(w, common): c * 37 for w, c in left.items()}
            # Preserve pattern masses but scramble the relative registrations.
            right = Counter()
            for w, c in left.items():
                right[_swap(w, rng.choice(actions))] += 11 * c
            yield left, right


def _fixtures():
    yield {"--": 7}, {"--": 2}, None
    yield {"--": 1, "1-": 1}, {"--": 1, "0-": 2}, 1
    yield {"0": 1, "1": 1}, {"0": 1, "1": 2}, 2
    yield {"0-": 2, "00": 5}, {"0-": 2, "10": 5}, 2
    yield {"00": 2, "01": 5, "11": 3}, {"00": 3, "10": 5, "11": 2}, None
    yield {"-0": 10**4500, "-1": 1}, {"-0": 10**4500 - 1, "-1": 2}, 2
    # A triangle through the ground vertex forces a three-factor certificate.
    yield (
        {"0-": 1, "-1": 2, "00": 3, "11": 3},
        {"0-": 7, "-1": 14, "01": 21, "10": 21},
        3,
    )
    # The three-bit parity requires the general signed-mask search.
    common = {"0--": 1, "-1-": 2, "--0": 3}
    yield (
        common | dict.fromkeys(("000", "011", "101", "110"), 4),
        common | dict.fromkeys(("001", "010", "100", "111"), 4),
        4,
    )
    # A cycle of four binary comparisons requires the graph search.
    common = dict.fromkeys(("00--", "11--", "-00-", "-11-", "--00", "--11"), 2)
    yield common | {"0--0": 3, "1--1": 3}, common | {"0--1": 3, "1--0": 3}, 4


def _invalid_inputs():
    for bad in (
        None,
        "01",
        ["01"],
        17,
        {},
        {"": 1},
        {0: 1},
        {"0": 1},
        {"01": 1, "010": 2},
        {"ZZ": 2},
        {"0 ": 1},
        {"01": -1},
        {"01": 0},
        {"01": 1.0},
        {"01": True},
        {"--": Fraction(1, 2)},
    ):
        for pair in ((bad, {"01": 1}), ({"01": 1}, bad)):
            try:
                compare(*pair)
            except ValueError:
                continue
            raise AssertionError(pair)


def _wide_equivalents():
    """Sparse equivalent inputs should never require the full 80-site cube."""
    words = ("0" * 80, "10" * 40, "1001" * 20)
    action = (0, 2, 30, 38, 64, 79)
    original = stereo_branch_law._spectrum

    def bounded(active, counts):
        # Fail safely if the sparse alignment shortcut regresses.
        assert active.bit_count() <= 16, "attempted a wide Walsh transform"
        return original(active, counts)

    cases = [
        dict(zip(words[: len(weights)], weights, strict=True))
        for weights in ((5,), (3, 3), (11, 7, 13))
    ]
    # The equal-mass pair alone admits two shifts. Another pattern fixes
    # the first bit and rules out one of those shifts.
    cases.append({words[0]: 3, words[1]: 3, "0" + "-" * 79: 1})
    with patch.object(stereo_branch_law, "_spectrum", bounded):
        for left in cases:
            right = {_swap(w, action): c * 19 for w, c in reversed(left.items())}
            result = compare(left, right)
            assert result["first_difference"] is None and result["certificate"] == []
            swaps = result["swaps"]
            assert swaps == sorted(set(swaps)) and all(0 <= i < 80 for i in swaps)
            assert {_swap(w, swaps): c * 19 for w, c in left.items()} == right
    print("Sparse alignments at 80 sites: one to three rows, including tied shifts.")


def _inconsistent(subset):
    mask = sign = 0
    for freq, change in subset:
        mask ^= freq
        sign ^= change
    return mask == 0 and sign == 1


def _circuits():
    """Check every absent/positive/negative choice on the seven nonzero masks."""
    checked = Counter()
    for assignment in product((None, 0, 1), repeat=7):
        eq = [(i, s) for i, s in enumerate(assignment, 1) if s is not None]
        length = next(
            (
                k
                for k in range(1, len(eq) + 1)
                if any(_inconsistent(row) for row in combinations(eq, k))
            ),
            None,
        )
        if length is None:
            continue
        signs = dict(eq)
        for order in (eq, eq[::-1]):
            found = _circuit(order)
            assert len(found) == len(set(found)) == length
            assert _inconsistent((i, signs[i]) for i in found)
        checked["mask" if 7 in signs else "graph"] += 1
    assert all(checked[k] for k in ("graph", "mask"))
    return checked


def main() -> None:
    """Verify orbit probabilities, certificates, invalid inputs and circuit lengths."""
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    _invalid_inputs()
    _wide_equivalents()
    counts = Counter(_check(a, b) for a, b in _random_cases())
    for a, b, expected in _fixtures():
        assert _check(a, b) == expected
        counts[expected] += 1
    print(
        "Population pairs by first difference (None means a common map):", dict(counts)
    )
    print("Inconsistent systems checked against subset enumeration:", dict(_circuits()))


if __name__ == "__main__":
    main()
