"""CIP descriptor collisions for one saturated ring of CH2 and simple CHX sites.

Number the physical ring in cyclic order. At CHX the frame is (previous carbon,
next carbon, X, H). At CH2 pass None. Restrict X to the eight groups listed in
SYMBOLS. No additional stereochemistry or isotopes are admitted.
"""

from dataclasses import dataclass

from every_size_ring_collision import uniform_witness
from halocycloalkane_priority import _constitution, _rs
from halogen_ring_injectivity import _matches

SYMBOLS = {
    "H": 1,
    "Me": 6,
    "NH2": 7,
    "OH": 8,
    "F": 9,
    "SH": 16,
    "Cl": 17,
    "Br": 35,
    "I": 53,
}


@dataclass(frozen=True)
class Verdict:
    injective: bool
    active_reflections: tuple[int, ...]  # physical offsets a in i -> a-i (mod n)


def _colours(substituents):
    z = tuple(substituents)
    if len(z) < 3 or any(type(x) is not int or x not in SYMBOLS.values() for x in z):
        raise ValueError("Expected a ring of at least three supported carbons")
    return z


def classify(substituents):
    """Linear-time decision on the indexed physical constitution, including CH2 gaps."""
    z = _colours(substituents)
    n = len(z)
    fixed = {(2 * i) % n for i, x in enumerate(z) if x != 1}
    rev = z[::-1]
    axes = tuple(n - 1 - k for k in _matches(z, rev + rev[:-1]) if n - 1 - k in fixed)
    return Verdict(sum(x != 1 for x in z) < 8 or len(axes) <= 1, axes)


def compact_assignments(substituents, hands):
    """Exact final letters. At a tied site scan the occupied half-cycle only.

    Absence (None) at a CHX focus is an observed outcome, never an unknown hand.
    Ring directions at nonaxial carbons are obtained on the physical constitution.
    """
    z = _colours(substituents)
    h = tuple(hands)
    if len(h) != len(z) or any(
        (v is not None if x == 1 else type(v) is not bool)
        for x, v in zip(z, h, strict=True)
    ):
        raise ValueError("Expected None at CH2 and Boolean hands at CHX")
    active = [i for i, x in enumerate(z) if x != 1]
    size = len(active)
    output = [None] * len(z)
    axial = set()
    for j in active:
        comparison = _constitution(z, j)
        if comparison is None:
            axial.add(j)
        else:
            output[j] = _rs(h[j], comparison[1])
    for idx, i in enumerate(active):
        if i not in axial:
            continue
        first = None
        for d in range(1, size // 2 + 1):
            p, m = active[(idx + d) % size], active[(idx - d) % size]
            plus = _rs(h[p], False) if p in axial else output[p]
            minus = _rs(h[m], True) if m in axial else output[m]
            if first is None:
                first = (plus, minus)
                continue
            like_plus, like_minus = plus == first[0], minus == first[1]
            if like_plus != like_minus:
                output[i] = _rs(h[i], like_plus)
                break
        else:
            if first is not None and first[0] != first[1]:
                output[i] = _rs(h[i], first[0] == "R").lower()
    return tuple(output)


def collision(substituents):
    """Return two inequivalent hand strings at physical locants (dot denotes CH2)."""
    z = _colours(substituents)
    verdict = classify(z)
    if verdict.injective:
        return None
    n = len(z)
    active = [i for i, x in enumerate(z) if x != 1]
    offsets = set(verdict.active_reflections)
    poles = [j for j, i in enumerate(active) if 2 * i % n in offsets]
    m = len(poles)
    q = len(active) // m
    if q == 1:
        packed = uniform_witness(m)
    else:
        if m == 3:
            u = (q - 1) // 2
            arcs = ("R" * u + "S" * u, "S" * u + "R" * u, "R" * u + "S" * u)
            choices = ("000", "011")
        else:
            arcs = ["S" * (q - 1)] * (m - 1) + ["R" * (q - 1)]
            choices = ("0" * m, "1" * (m - 1) + "0")
        bits = ["0"] * len(active)
        for pole, arc in zip(poles, arcs, strict=True):
            for d, wanted in enumerate(arc, 1):
                j = (pole + d) % len(active)
                comparison = _constitution(z, active[j])
                assert comparison is not None
                bits[j] = "0" if _rs(False, comparison[1]) == wanted else "1"
        result = []
        for axial in choices:
            for j, b in zip(poles, axial, strict=True):
                bits[j] = b
            result.append("".join(bits))
        packed = tuple(result)

    def expand(word):
        it = iter(word)
        return "".join(next(it) if x != 1 else "." for x in z)

    return tuple(expand(word) for word in packed)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "groups",
        nargs="+",
        choices=tuple(SYMBOLS),
        help="one per carbon in ring order; H denotes CH2",
    )
    sequence = [SYMBOLS[s] for s in parser.parse_args().groups]
    decision = classify(sequence)
    print("Every configuration identifiable:", decision.injective)
    print(
        "Reflections fixing occupied carbons (zero-based offsets):",
        decision.active_reflections,
    )
    pair = collision(sequence)
    if pair is not None:
        for word in pair:
            hands = [None if c == "." else c == "1" for c in word]
            print(word, "".join(c or "." for c in compact_assignments(sequence, hands)))
