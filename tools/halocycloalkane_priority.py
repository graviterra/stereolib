"""CIP for a saturated carbon cycle with H and at most one simple substituent per carbon.

Number the carbons in either cyclic direction. A True hand denotes clockwise
in the ligand order (previous carbon, next carbon, substituent, hydrogen).
Use None at CH2 and a boolean local tetrahedral parity elsewhere, even at a redundant site.
Substituents are coded by their first atomic number: H, Me, NH2, OH, F, SH, Cl, Br or I.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class Assignment:
    """A positive direction means that the next numbered ring carbon wins."""

    descriptor: str | None
    rule: str
    distance: int | None
    positive_wins: bool | None


def _rs(clockwise, positive_wins):
    # In primary assignments X is first or third, H last. In both
    # cases giving prev priority yields the parity of (prev,next,X,H).
    return "R" if clockwise != positive_wins else "S"


def _constitution(z, i):
    n = len(z)
    for d in range(1, (n - 1) // 2 + 1):
        a, b = z[(i + d) % n], z[(i - d) % n]
        if a != b:
            return d, a > b
    return None


def assignments(substituents, clockwise):
    """Return the full ordinary or pseudoasymmetric descriptor (or None) at each vertex."""
    z, h = tuple(substituents), tuple(clockwise)
    n = len(z)
    if n < 3 or len(h) != n or any(a not in (1, 6, 7, 8, 9, 16, 17, 35, 53) for a in z):
        raise ValueError(
            "Expected a cycle of size ≥3 with H, Me, NH2, OH, F, SH, Cl, Br or I at each site"
        )
    if not all(
        (v is None if x == 1 else isinstance(v, bool))
        for x, v in zip(z, h, strict=True)
    ):
        raise ValueError(
            "Specify None at CH2 and a boolean frame parity at every CHX site"
        )
    mismatch = [_constitution(z, i) for i in range(n)]

    def auxiliary(i, q, d):
        # In the linearized digraph rooted at i, carbon j is d steps out
        # on arm q. Its outward route reaches its terminal duplicate of i
        # after n-d more steps. The inward route still sees a real carbon.
        j = (i + q * d) % n
        m = mismatch[j]
        positive = m[1] if m is not None and m[0] < n - d else q == -1
        # At the last real carbon, a methyl outranks the duplicate root
        # ([H,H,H] vs phantom atoms), moving to second in its local order.
        return _rs(bool(h[j]) ^ (z[j] == 6 and d == n - 1), positive)

    result = []
    for i, m in enumerate(mismatch):
        if z[i] == 1:
            result.append(Assignment(None, "methylene", None, None))
            continue
        if m is not None:
            d, pos = m
            result.append(Assignment(_rs(h[i], pos), "1a", d, pos))
            continue
        donors = [d for d in range(1, n) if z[(i + d) % n] != 1]
        if not donors:
            result.append(Assignment(None, "tie", None, None))
            continue
        first = donors[0]
        plus, minus = auxiliary(i, 1, first), auxiliary(i, -1, first)
        for d in donors[1:]:
            x = auxiliary(i, 1, d) == plus
            y = auxiliary(i, -1, d) == minus
            if x != y:
                result.append(Assignment(_rs(h[i], x), "4b", d, x))
                break
        else:
            if plus != minus:
                pos = plus == "R"
                result.append(Assignment(_rs(h[i], pos).lower(), "5", first, pos))
            else:
                result.append(Assignment(None, "tie", None, None))
    return result
