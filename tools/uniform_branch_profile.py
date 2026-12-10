"""Auxiliary priority profiles for a uniform saturated carbon ring with two distinct pendants.

Hands use (previous ring carbon, next ring carbon, higher pendant, lower pendant),
where pendant order is their decreasing rooted constitutional key. Profiles are
positive-arm R indicators for hand zero at distances one through floor(n/2).
"""

from itertools import combinations

from heterocycle_ring_recovery import DUPLICATE, _combine, _pendant_key


def _size(n):
    if type(n) is not int or n < 3:
        raise ValueError("Expected an integer ring size of at least three")


def profile(n: int, pair) -> str:
    """Return the actual profile for an unordered pair of distinct admitted pendant trees."""
    _size(n)
    pair = tuple(pair)
    if len(pair) != 2:
        raise ValueError("Expected exactly two side groups per site")
    a, b = sorted(map(_pendant_key, pair), reverse=True)
    if a == b:
        raise ValueError("Uniform sites must have constitutionally distinct pendants")
    q = n // 2
    keys = [DUPLICATE]
    for _ in range(n + q - 1):
        keys.append(_combine(6, [keys[-1], a, b]))
    # The inward ring arm wins. A side between the inward and outward arm
    # keys changes the local permutation parity exactly once.
    return "".join(
        str(
            int(
                (keys[n - d - 1] < a < keys[n + d - 1])
                ^ (keys[n - d - 1] < b < keys[n + d - 1])
            )
        )
        for d in range(1, q + 1)
    )


def _read_profile(n, mask):
    _size(n)
    if not isinstance(mask, str) or len(mask) != n // 2 or set(mask) - {"0", "1"}:
        raise ValueError("Expected a binary profile of length floor(n/2)")


def normalized(mask: str) -> str:
    """Complement all bits if necessary to set the first to zero.

    This preserves the injectivity problem. For an originally leading one,
    the normalized map exchanges lowercase r and s in the raw output.
    """
    if not isinstance(mask, str) or not mask or set(mask) - {"0", "1"}:
        raise ValueError("Expected a nonempty binary profile")
    return mask.translate(str.maketrans("01", "10")) if mask[0] == "1" else mask


def candidates(n: int):
    """Yield normalized profiles with at most two changes; realizability is not assumed."""
    _size(n)
    q = n // 2
    for k in range(3):
        for switches in combinations(range(1, q), k):
            yield "".join(str(sum(s <= i for s in switches) % 2) for i in range(q))


def _labels(h, mask):
    n = len(h)
    out = []
    for i, focus in enumerate(h):
        a, b = h[(i + 1) % n], h[(i - 1) % n]
        for d in range(2, n // 2 + 1):
            x = h[(i + d) % n] == a
            y = h[(i - d) % n] == b
            if x != y:
                # The same depth-specific parity adjustment applies to both arms.
                pos = x ^ (mask[d - 1] != mask[0])
                out.append("R" if (focus == "1") != pos else "S")
                break
        else:
            if a == b:
                pos = (a == "1") ^ (mask[0] == "1")
                out.append("r" if (focus == "1") != pos else "s")
            else:
                out.append(".")
    return "".join(out)


def descriptors(hands: str, mask: str) -> str:
    """Return indexed R/S/r/s/. for a hand string and an unnormalized profile."""
    if not isinstance(hands, str) or set(hands) - {"0", "1"}:
        raise ValueError("Expected a binary cyclic hand string")
    _read_profile(len(hands), mask)
    return _labels(hands, mask)


def _representative(h):
    reflected = h[::-1].translate(str.maketrans("01", "10"))
    return min(v[i:] + v[:i] for v in (h, reflected) for i in range(len(h)))


def collision(n: int, mask: str) -> tuple[str, str] | None:
    """Find a collision between signed dihedral orbits by exhaustive finite search."""
    _read_profile(n, mask)
    seen = {}
    for value in range(1 << n):
        h = f"{value:0{n}b}"
        labels = _labels(h, mask)
        earlier = seen.setdefault(labels, h)
        if h != earlier and _representative(h) != _representative(earlier):
            return earlier, h
    return None


def census(n: int) -> dict[str, tuple[str, str] | None]:
    """Map each abstract candidate profile to one collision, or None if injective."""
    return {mask: collision(n, mask) for mask in candidates(n)}
