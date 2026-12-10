"""Recover an indexed hand word from one rooted arm and its focus descriptor.

An arm letter is the uppercase auxiliary at that particular occurrence in the
unrolled digraph. It is additional information, distinct from that physical
atom's final descriptor. Read each other active site once, in positive cyclic
order from the focus, skipping inactive carbons and O/S ring linkers.
"""

from collections.abc import Iterable
from dataclasses import dataclass

from affine_ring_inverse import Site, _walks
from heterocycle_ring_recovery import _letter, _sites


def _word(h):
    return "".join("." if x is None else str(int(x)) for x in h)


def _hands(values, active):
    if isinstance(values, str):
        if set(values) - set("01."):
            raise ValueError("Expected a physical hand string over .01")
        h = tuple(None if c == "." else c == "1" for c in values)
    else:
        h = tuple(values)
    if len(h) != len(active) or any(
        (type(x) is not bool if marked else x is not None)
        for x, marked in zip(h, active, strict=True)
    ):
        raise ValueError("Expected one Boolean at each active site and None elsewhere")
    return h


@dataclass(frozen=True)
class Arm:
    """Constitution-dependent orientation offsets for repeated readings at one focus."""

    focus: int
    active: tuple[bool, ...]
    donors: tuple[int, ...]
    positive_zero_r: tuple[bool, ...]
    negative_zero_r: tuple[bool, ...]
    negative_donors: tuple[int, ...]
    tied: bool
    focus_zero_r: bool

    def _descriptor(self, h, plus):
        is_r = h[self.focus] ^ self.focus_zero_r
        if not self.tied:
            return "R" if is_r else "S"
        if not plus:
            return None
        minus = tuple(
            h[j] ^ b
            for j, b in zip(self.negative_donors, self.negative_zero_r, strict=True)
        )
        for p, m in zip(plus[1:], minus[1:], strict=True):
            like_positive = p == plus[0]
            if like_positive != (m == minus[0]):
                return "R" if is_r ^ like_positive else "S"
        if plus[0] == minus[0]:
            return None
        return "r" if is_r ^ plus[0] else "s"

    def encode(self, hands: Iterable[bool | None] | str) -> tuple[str, str | None]:
        """Return the positive arm's auxiliary letters and the final focus descriptor."""
        h = _hands(hands, self.active)
        plus = tuple(
            h[j] ^ b for j, b in zip(self.donors, self.positive_zero_r, strict=True)
        )
        return "".join("R" if p else "S" for p in plus), self._descriptor(h, plus)

    def decode(self, letters: str, focus_descriptor: str | None) -> tuple[str, ...]:
        """Return all compatible indexed hands. A contradictory reading returns ()."""
        if (
            not isinstance(letters, str)
            or len(letters) != len(self.donors)
            or set(letters) - {"R", "S"}
        ):
            raise ValueError("Expected one uppercase R or S at each other active site")
        if focus_descriptor not in (None, "R", "S", "r", "s"):
            raise ValueError("Expected an observed focus descriptor R/S/r/s or None")
        plus = tuple(c == "R" for c in letters)
        h = [None] * len(self.active)
        for j, b, p in zip(self.donors, self.positive_zero_r, plus, strict=True):
            h[j] = p ^ b
        result = []
        for bit in (False, True):
            h[self.focus] = bit
            if self._descriptor(h, plus) == focus_descriptor:
                result.append(_word(h))
        return tuple(result)


def compile_arm(sites: Iterable[Site], focus: int) -> Arm:
    """Compile both rooted arm offsets on a known C/O/S cycle, in the caller's frame."""
    zs, sides = _sites(sites)
    n = len(zs)
    active = tuple(bool(p) and p[0] != p[1] for p in sides)
    if type(focus) is not int or not 0 <= focus < n or not active[focus]:
        raise ValueError("Expected the physical index of an active ring carbon")
    left, right = (_walks(zs, sides, focus, step) for step in (1, -1))
    tied = left[0] == right[0]
    a, b = sides[focus]
    focus_keys = (
        ((left[0], True), (right[0], False), (a, False), (b, False))
        if tied
        else (left[0], right[0], a, b)
    )

    def arm(step):
        donors = []
        offsets = []
        for d in range(1, n):
            t = d * step
            j = (focus + t) % n
            if active[j]:
                donors.append(j)
                offsets.append(_letter((left[t], right[t], *sides[j]), False) == "R")
        return tuple(donors), tuple(offsets)

    donors, positive = arm(1)
    negative_donors, negative = arm(-1) if tied else ((), ())
    return Arm(
        focus,
        active,
        donors,
        positive,
        negative,
        negative_donors,
        tied,
        _letter(focus_keys, False) == "R",
    )


def encode(
    sites: Iterable[Site], hands: Iterable[bool | None] | str, focus: int
) -> tuple[str, str | None]:
    """Return (positive occurrence letters, final focus descriptor)."""
    return compile_arm(sites, focus).encode(hands)


def decode(
    sites: Iterable[Site], focus: int, letters: str, focus_descriptor: str | None
) -> tuple[str, ...]:
    """Return the compatible physical '.01' words in the original pendant order."""
    return compile_arm(sites, focus).decode(letters, focus_descriptor)


def stereo_key(sites: Iterable[Site], hands: Iterable[bool | None] | str) -> tuple:
    """Canonical constitution and stereo tuple across cyclic numbering and pendant order.

    This is an in-memory comparison key for the admitted domain. Reflection of
    the ring numbering flips the cyclic hand at each active site. An independent
    physical mirror inversion is not included in the equivalence relation.
    """
    zs, sides = _sites(sites)
    active = tuple(bool(p) and p[0] != p[1] for p in sides)
    h = _hands(hands, active)
    n = len(zs)
    colors = tuple(
        (z, tuple(sorted(p, reverse=True))) for z, p in zip(zs, sides, strict=True)
    )
    parity = tuple(
        bit ^ (p[0] < p[1]) if bit is not None else None
        for bit, p in zip(h, sides, strict=True)
    )

    def reading(start, step):
        indices = ((start + step * j) % n for j in range(n))
        return tuple(
            (colors[i], -1 if parity[i] is None else int(parity[i] ^ (step < 0)))
            for i in indices
        )

    return min(reading(i, step) for i in range(n) for step in (1, -1))
