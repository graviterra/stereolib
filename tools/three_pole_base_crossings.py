"""Exact labelled K3,n motion class with any subset of apex sides fixed.

The base consists of three ordered sites. Pass zero-based apex indices in `strict`
for the vertices that must stay off the base plane. Other vertices can cross.
"""

from fractions import Fraction
from itertools import combinations, product

from alkene_ring_linking import embedded
from three_pole_ring_motion import (
    _cross,
    _dot,
    _point,
    _sub,
    endpoint,
    one_side_name,
)


def _blocks(profile):
    """Read the ordered majority SCCs from three canonical ballots."""
    prefix = [set() for _ in profile]
    blocks = []
    start = 0
    for i, column in enumerate(zip(*profile, strict=True), 1):
        for seen, x in zip(prefix, column, strict=True):
            seen.add(x)
        if prefix[0] == prefix[1] == prefix[2]:
            blocks.append(tuple(row[start:i] for row in profile))
            start = i
    return blocks


def class_from_orders(chambers, strict=()):
    """Return the circular SCC list and its two cuts among fixed SCCs."""
    negative, positive = (one_side_name(rows) for rows in chambers)
    marked = frozenset(strict)
    if set(negative[0]) & set(positive[0]):
        raise ValueError("an apex cannot belong to both sides")
    if not marked <= set(negative[0]) | set(positive[0]):
        raise ValueError("unknown strict apex")
    arcs = (_blocks(positive), list(reversed(_blocks(negative))))
    circle = []
    anchors = []
    for sign, arc in zip((1, -1), arcs, strict=True):
        for block in arc:
            x = min(block[0])
            fixed = len(block[0]) > 1 or x in marked
            if fixed:
                anchors.append(len(circle))
            circle.append((block, sign if fixed else 0))
    cuts = ()
    if anchors:

        def preceding(cut):
            previous = next((a for a in reversed(anchors) if a < cut), anchors[-1])
            return min(circle[previous][0][0])

        cuts = (preceding(0), preceding(len(arcs[0])))
    if circle:
        i = min(range(len(circle)), key=lambda j: min(circle[j][0][0]))
        circle = circle[i:] + circle[:i]
    return tuple(sorted(marked)), tuple(circle), cuts


def _tilt_collinear_base(base, apices):
    """Make one rational first step before any positive affine-minor root."""
    e = _sub(base[1], base[0])
    w = (1, 0, 0) if any(_cross(e, (1, 0, 0))) else (0, 1, 0)
    fixed = (*base[:2], *apices)
    start = base[2]
    end = tuple(a + b for a, b in zip(start, w, strict=True))
    step = Fraction(1)

    def minor(offset, spans, axes):
        v = [[row[i] for i in axes] for row in (*spans, offset)]
        if len(axes) == 1:
            return v[0][0]
        if len(axes) == 2:
            a, b = v
            return a[0] * b[1] - a[1] * b[0]
        return _dot(v[0], _cross(v[1], v[2]))

    for dim in (1, 2, 3):
        for pivot, *others in combinations(fixed, dim):
            spans = tuple(_sub(row, pivot) for row in others)
            for axes in combinations(range(3), dim):
                a = minor(_sub(start, pivot), spans, axes)
                b = minor(_sub(end, pivot), spans, axes)
                if a and a != b:
                    root = a / (a - b)
                    if root > 0:
                        step = min(step, root / 2)
    return (*base[:2], tuple(a + step * b for a, b in zip(start, w, strict=True)))


def motion_name(base, apices, strict=()):
    """Read an exact endpoint, including free apices currently in the base plane."""
    base, apices = tuple(map(_point, base)), tuple(map(_point, apices))
    marked = frozenset(strict)
    if len(base) != 3:
        raise ValueError("three ordered base sites required")
    if len(set(base + apices)) != len(base) + len(apices):
        raise ValueError("coincident vertices")
    embedded(base + apices, list(product(range(3), range(3, 3 + len(apices)))))
    if not any(_cross(_sub(base[1], base[0]), _sub(base[2], base[0]))):
        if marked:
            raise ValueError("a strict apex requires a noncollinear base")
        base = _tilt_collinear_base(base, apices)
    o, p, q = base
    e, f = _sub(p, o), _sub(q, o)
    normal = _cross(e, f)
    den = _dot(normal, normal)
    heights = []
    planar_weights = []
    bound = Fraction(0)
    for i, apex in enumerate(apices):
        v = _sub(apex, o)
        h = _dot(v, normal) / den
        heights.append(h)
        x, y = (_dot(v, w) / den for w in (_cross(f, normal), _cross(normal, e)))
        bary = (1 - x - y, x, y)
        if h:
            bound = max(bound, *(abs(a / h) for a in bary))
        elif i in marked:
            raise ValueError("strict apex in base plane")
        else:
            planar_weights.extend(abs(a) for a in bary if a)
    if planar_weights:
        # Every nonzero moving score has magnitude larger than every static
        # score for all 0 < t <= step. Moving/moving comparisons stay fixed.
        step = min(planar_weights) / (1 + bound)
        apices = tuple(
            a if h else tuple(w + step * z for w, z in zip(a, normal, strict=True))
            for a, h in zip(apices, heights, strict=True)
        )
    return class_from_orders(endpoint(base, apices)[1], marked)
