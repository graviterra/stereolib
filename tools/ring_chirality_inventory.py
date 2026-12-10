"""Count molecular configurations and their mirrors on a fixed saturated C/O/S monocycle.

Input notation and pendant restrictions are those of heterocycle_ring_recovery.
The enumeration works on local tetrahedral configurations, without energetic or
spatial constraints. At least three active ring sites are required.
"""

from dataclasses import dataclass
from math import gcd

from heterocycle_ring_recovery import _sites


@dataclass(frozen=True)
class Inventory:
    active: int
    rotations: int
    reflections: int
    configurations: int
    achiral: int
    enantiomer_pairs: int
    # On odd active size: positive lowercase count -> number of achiral molecules.
    # Even sizes have no distribution asserted.
    lowercase_spectrum: tuple[tuple[int, int], ...] | None


def inventory(sites):
    """Exact signed-dihedral orbit counts and odd-size lowercase multiplicities."""
    zs, sides = _sites(sites)
    n = len(zs)
    colors = tuple(
        (atom, tuple(sorted(pair))) for atom, pair in zip(zs, sides, strict=True)
    )
    active = tuple(i for i, pair in enumerate(sides) if pair and pair[0] != pair[1])
    a = len(active)
    if a < 3:
        raise ValueError("At least three active ring carbons are required")
    rotations = [k for k in range(n) if colors[k:] + colors[:k] == colors]
    reflections = [
        k for k in range(n) if all(colors[j] == colors[(k - j) % n] for j in range(n))
    ]
    ordinary = mirror = 0
    for k in rotations:
        order = n // gcd(n, k)
        fixed = 1 << (a // order)
        ordinary += fixed
        if order % 2 == 0:
            mirror += fixed
    for k in reflections:
        f = sum((2 * i - k) % n == 0 for i in active)
        mirror += 1 << ((a + f) // 2)
        if f == 0:
            ordinary += 1 << (a // 2)
    group = len(rotations) + len(reflections)
    total, achiral = ordinary // group, mirror // group
    assert ordinary % group == mirror % group == 0 and (total - achiral) % 2 == 0
    spectrum = None
    if a % 2:
        exact = {}
        for d in range(len(rotations), 0, -1):
            if len(rotations) % d:
                continue
            multiple = (1 << ((a // d - 1) // 2)) if reflections else 0
            exact[d] = multiple - sum(
                number for t, number in exact.items() if t % d == 0
            )
        spectrum = tuple(sorted((d, k) for d, k in exact.items() if k))
        assert sum(k for _, k in spectrum) == achiral
    return Inventory(
        a,
        len(rotations),
        len(reflections),
        total,
        achiral,
        (total - achiral) // 2,
        spectrum,
    )
