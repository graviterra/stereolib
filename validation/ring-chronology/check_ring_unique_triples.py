"""Exact obstruction to three *unique* hidden signs for three parity triples.

Each visible triple must have the same sign product. A scalar equation on
the joint sign cube suffices for testing realizability. Homogenize an affine
system by tying its reference to the first visible sign (reversal preserves
the relation), then use a generic real combination of its equations.

The three hidden magnitudes are linear forms in three strictly positive
parameters. All branches use integer arithmetic, with no coefficient bound.
"""

import json
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from itertools import combinations_with_replacement, pairwise, product
from math import gcd, prod

Form = tuple[int, int, int]
Triple = tuple[Form, Form, Form]
Axis = tuple[int, ...]
Profile = tuple[Axis, ...]

# Coefficients of u <= v <= w in positive parameters. A zero hidden weight
# would already give at least two witnesses for every accepted input.
CHAMBERS: dict[str, Triple] = {
    "u<v<w, w>u+v": ((1, 0, 0), (1, 1, 0), (2, 1, 1)),
    "u<v<w, w<u+v": ((1, 0, 1), (1, 1, 1), (1, 1, 2)),
    "u<v<w, w=u+v": ((1, 0, 0), (1, 1, 0), (2, 1, 0)),
    "u=v<w, w>2u": ((1, 0, 0), (1, 0, 0), (2, 1, 0)),
    "u=v<w, w<2u": ((1, 1, 0), (1, 1, 0), (1, 2, 0)),
    "u=v<w, w=2u": ((1, 0, 0), (1, 0, 0), (2, 0, 0)),
    "u<v=w": ((1, 0, 0), (1, 1, 0), (1, 1, 0)),
    "u=v=w": ((1, 0, 0), (1, 0, 0), (1, 0, 0)),
}


def add(*forms: Form) -> Form:
    x, y, z = map(sum, zip(*forms, strict=True))
    return x, y, z


def scale(n: int, a: Form) -> Form:
    return n * a[0], n * a[1], n * a[2]


def primitive(a: Form) -> Form:
    d = gcd(*a)
    return a[0] // d, a[1] // d, a[2] // d


@dataclass(frozen=True)
class Space:
    """A homogeneous subspace meeting the open positive octant."""

    normal: Form | None = None
    ray: Form | None = None

    def impose(self, equation: Form) -> "Space | None":
        """Intersect with equation = 0. Return None if positivity is lost."""
        if not any(equation):
            return self
        if self.ray is not None:
            value = sum(a * b for a, b in zip(self.ray, equation, strict=True))
            return self if value == 0 else None
        if self.normal is None:
            if min(equation) < 0 < max(equation):
                return Space(normal=primitive(equation))
            return None
        x, y, z = self.normal
        u, v, w = equation
        axis = (y * w - z * v, z * u - x * w, x * v - y * u)
        if not any(axis):
            return self
        if max(axis) < 0:
            axis = scale(-1, axis)
        return Space(ray=primitive(axis)) if min(axis) > 0 else None


def spectrum(weights: Triple) -> tuple[list[Form], list[Form]]:
    """Order the eight scores, keeping only multiplicity-one scores usable."""
    scores = sorted(
        (
            add(*(scale(s, a) for s, a in zip(signs, weights, strict=True)))
            for signs in product((-1, 1), repeat=3)
        ),
        key=sum,
    )
    for a, b in pairwise(scores):
        if min(add(b, scale(-1, a))) < 0:
            raise AssertionError(("order depends on parameters", weights, a, b))
    return scores, [x for x in scores if scores.count(x) == 1]


def profiles(size: int) -> Iterator[Profile]:
    """Record each positive-product block with the other two at their minima."""
    for first in range(size - 3):
        # After centering, a constant or a 2+2 split overlaps its negative.
        # Reversing just this block would accept a mixed-product input.
        options = [
            t
            for t in combinations_with_replacement(range(first, size), 4)
            if t[0] == first and (t[0] != t[1] or t[2] != t[3])
        ]
        for axes in combinations_with_replacement(options, 3):
            # From each axis maximum, climb through the other two blocks.
            steps = sum(len(set(axis)) - 1 for axis in axes)
            if all(axis[-1] + steps - (len(set(axis)) - 1) < size for axis in axes):
                yield axes


def blocks(axes: Profile, usable: list[Form]) -> list[set[Form]]:
    """The four block scores have mean zero. Work at scale four throughout."""
    result = []
    for axis in axes:
        offset = scale(-1, add(*(usable[i] for i in axis)))
        result.append({add(scale(4, usable[i]), offset) for i in axis})
    return result


def fit_accepted(
    base: Space, visible: list[set[Form]], usable: list[Form]
) -> set[Space]:
    """Every all-positive-product sum must equal a uniquely usable score."""
    spaces = {base}
    for choices in product(*visible):
        value = add(*choices)
        equations = [add(value, scale(-4, h)) for h in usable]
        spaces = {
            result
            for space in spaces
            for eq in equations
            if (result := space.impose(eq)) is not None
        }
        if not spaces:
            break
    return spaces


def forced_collision(
    space: Space, visible: list[set[Form]], scores: list[Form]
) -> bool:
    """A single forced mixed-product collision excludes an entire subspace."""
    for choices in product(*visible):
        for changed in choices:
            mixed = add(*choices, scale(-2, changed))
            for h in scores:
                if space.impose(add(mixed, scale(-4, h))) == space:
                    return True
    return False


def verify_chamber(weights: Triple) -> dict[str, int]:
    scores, usable = spectrum(weights)
    candidates = centered = accepted = 0
    for axes in profiles(len(usable)):
        candidates += 1
        # The common first score must equal the sum of the three minima.
        # This says that the sum of the twelve recorded scores is 8 times it.
        first = usable[axes[0][0]]
        total = add(*(usable[i] for axis in axes for i in axis))
        base = Space().impose(add(total, scale(-8, first)))
        if base is None:
            continue
        centered += 1
        visible = blocks(axes, usable)
        spaces = fit_accepted(base, visible, usable)
        if spaces:
            accepted += 1
        for space in spaces:
            if not forced_collision(space, visible, scores):
                raise AssertionError(("unresolved", weights, axes, space))
    return {
        "usable_scores": len(usable),
        "profiles": candidates,
        "centered": centered,
        "fit_accepted": accepted,
        "unresolved": 0,
    }


def witnesses() -> dict[str, dict[int, int]]:
    """Test three unrestricted signs and four unique signs on the full cube."""
    three: Counter[int] = Counter()
    four: Counter[int] = Counter()
    for row in product((-1, 1), repeat=9):
        parts = [row[i : i + 3] for i in (0, 3, 6)]
        wanted = len({prod(part) for part in parts}) == 1
        a, b, c = map(sum, parts)
        k = sum(
            a - 2 * x == b - 2 * y == c - 2 * z
            for x, y, z in product((-1, 1), repeat=3)
        )
        j = sum(
            a + b == 2 * x + 4 * y and a + c == 2 * z + 4 * t
            for x, y, z, t in product((-1, 1), repeat=4)
        )
        if bool(k) != wanted or j != int(wanted):
            raise AssertionError((row, wanted, k, j))
        three[k] += 1
        four[j] += 1
    return {"three_hidden": dict(three), "four_hidden": dict(four)}


def replay() -> dict:
    results = {name: verify_chamber(weights) for name, weights in CHAMBERS.items()}
    totals = {
        key: sum(r[key] for r in results.values())
        for key in ("profiles", "centered", "fit_accepted", "unresolved")
    }
    if totals != {
        "profiles": 7768,
        "centered": 2514,
        "fit_accepted": 121,
        "unresolved": 0,
    }:
        raise AssertionError(totals)
    return {"totals": totals, "chambers": results, "witness_counts": witnesses()}


if __name__ == "__main__":
    print(json.dumps(replay(), sort_keys=True, indent=2))
