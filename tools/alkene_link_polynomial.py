"""Compute the framing-corrected Kauffman bracket of two carbon cycles from a regular diagram.

Removing only the self-crossing writhe makes the result independent of
orientations of the two rings. Exponents are powers of A, with q = A**(-4).
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb


def bracket(words, *, oriented=False, max_crossings=16):
    """Laurent coefficients from two cyclic words (crossing, over, oriented sign)."""
    if len(words) != 2:
        raise ValueError("two cyclic words required")
    visits = defaultdict(list)
    arcs = []
    next_port = 0
    empty = 0
    for i, word in enumerate(words):
        if not word:
            empty += 1
            continue
        start = next_port
        for key, over, sign in word:
            if sign not in (-1, 1) or type(over) is not bool:
                raise ValueError("unexpected crossing data")
            visits[key].append((over, sign, i, next_port, next_port+1))
            next_port += 2
        for k in range(start, next_port, 2):
            arcs.append((k+1, k+2 if k+2 < next_port else start))
    if len(visits) > max_crossings:
        raise ValueError("state-sum limit exceeded; supply a simpler regular projection")
    choices = []
    writhe = 0
    for visits_at_site in visits.values():
        if len(visits_at_site) != 2:
            raise ValueError("each crossing must occur twice")
        (under, s, i, a, b), (over, t, j, c, d) = sorted(visits_at_site)
        if under or not over or s != t:
            raise ValueError("inconsistent crossing signs or heights")
        if oriented or i == j:
            writhe += s
        seifert, other = ((a,d),(b,c)), ((a,c),(b,d))
        choices.append((seifert, other) if s > 0 else (other, seifert))
    poly = Counter()
    for state in product((0, 1), repeat=len(choices)):
        parent = list(range(next_port))
        def root(a):
            while a != parent[a]:
                a = parent[a]
            return a
        def join(a,b):
            parent[root(a)] = root(b)
        for a,b in arcs:
            join(a,b)
        for resolutions, k in zip(choices, state, strict=True):
            for a,b in resolutions[k]:
                join(a,b)
        circles_minus_one = empty + sum(v == i for i,v in enumerate(parent)) - 1
        exp = len(choices)-2*sum(state)-3*writhe
        factor = (-1 if (circles_minus_one+writhe) % 2 else 1)
        for k in range(circles_minus_one+1):
            poly[exp+2*circles_minus_one-4*k] += factor*comb(circles_minus_one,k)
    return dict(sorted((power, c) for power,c in poly.items() if c))
