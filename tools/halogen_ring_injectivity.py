"""Exact recovery criterion on saturated rings with one H and one halogen per carbon."""

from dataclasses import dataclass
from math import gcd, isqrt


@dataclass(frozen=True)
class Verdict:
    injective: bool
    vertex_reflections: tuple[int, ...]  # a denotes i -> a-i modulo n


def _matches(pattern, stream):
    """Start offsets of all occurrences, including overlaps (KMP)."""
    n = len(pattern)
    failure = [0] * n
    j = 0
    for i in range(1, n):
        while j and pattern[i] != pattern[j]:
            j = failure[j-1]
        if pattern[i] == pattern[j]:
            j += 1
        failure[i] = j
    j = 0
    for i, value in enumerate(stream):
        while j and value != pattern[j]:
            j = failure[j-1]
        if value == pattern[j]:
            j += 1
        if j == n:
            yield i - n + 1
            j = failure[j-1]


def classify(halogens):
    """In O(n), decide injectivity for every stereochemical configuration.

    Use atomic numbers 9, 17, 35 and 53. A negative verdict asserts the existence
    of a collision for this constitution, not ambiguity of every descriptor word.
    """
    z = tuple(halogens)
    n = len(z)
    if n < 3 or any(type(v) is not int or v not in (9, 17, 35, 53) for v in z):
        raise ValueError("Expected at least three ring sites, each with H and F, Cl, Br or I")
    rev = z[::-1]
    axes = tuple(n-1-k for k in _matches(z, rev + rev[:-1])
                 if n % 2 or (n-1-k) % 2 == 0)
    return Verdict(n < 8 or len(axes) < 2, axes)


def collision(halogens):
    """Return two inequivalent indexed hand words, or None if recovery is unique."""
    from every_size_ring_collision import uniform_witness
    from halocycloalkane_priority import assignments

    z = tuple(halogens)
    decision = classify(z)
    if decision.injective:
        return None
    n = len(z)
    axis_set = set(decision.vertex_reflections)
    poles = [i for i in range(n) if (2*i) % n in axis_set]
    m = len(poles)
    q = n // m
    if q == 1:
        return uniform_witness(n)
    baseline = assignments(z, [False]*n)
    h = ["0"]*n
    if m == 3:
        u = (q-1)//2
        arcs = ["R"*u + "S"*u, "S"*u + "R"*u, "R"*u + "S"*u]
        axial = ("000", "011")
    else:
        arcs = ["S"*(q-1)] * (m-1) + ["R"*(q-1)]
        axial = ("0"*m, "1"*(m-1)+"0")
    for i, arc in zip(poles, arcs, strict=True):
        for d, wanted in enumerate(arc, 1):
            j = (i+d) % n
            h[j] = str(int(baseline[j].descriptor != wanted))
    result = []
    for bits in axial:
        for i, bit in zip(poles, bits, strict=True):
            h[i] = bit
        result.append("".join(h))
    return tuple(result)


def _divisors(n):
    for d in range(1, isqrt(n)+1):
        if n % d == 0:
            yield d
            if d != n//d:
                yield n//d


def ambiguous_constitutions(n, palette_size):
    """Count indexed halogen patterns with any collision, without listing patterns."""
    if type(n) is not int or n < 3 or type(palette_size) is not int or not 1 <= palette_size <= 4:
        raise ValueError("Expected n >= 3 and a palette of one to four distinct halogens")
    if n < 8:
        return 0
    divisors = sorted(_divisors(n))
    # A reflection a can matter only via its parity. Count primitive period-p
    # indexed words fixed by it by subtracting all proper minimal periods.
    primitive = {}
    count = 0
    for p in divisors:
        r = n//p
        for a in (0, 1):
            g = gcd(2,p)
            fixed = g if a % g == 0 else 0
            primitive[p,a] = palette_size**((p+fixed)//2) - sum(
                primitive[d,a] for d in divisors if d < p and p%d == 0)
            offsets = (p+1)//2 if a == 0 else p//2
            vertex_axes = r if n%2 else (r//2 if p%2 else (r if a == 0 else 0))
            if vertex_axes >= 2:
                count += offsets*primitive[p,a]
    return count
