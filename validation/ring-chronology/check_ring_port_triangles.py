"""Finite rectangle test for a single repeated singleton weight at excess three.

The six graph edges are two-bit masks on four gauge labels. Each event is
a set of words where a given edge supports D, or where it supports P or M.
All variables in this search are finite. No real weights are sampled.
"""

import json
from functools import cache
from itertools import product

EDGES = tuple(i for i in range(16) if i.bit_count() == 2)
TRIANGLES = tuple((p, m, p ^ m) for p, m in product(EDGES, repeat=2) if p ^ m in EDGES)
EVENTS = (*EDGES, *EDGES)


def flags(p, m, d):
    return (1 << EDGES.index(p)) | (1 << EDGES.index(m)) | (64 << EDGES.index(d))


# Bit i tests the event carried by EVENTS[i]. The two copies stand for
# the P-or-M and D events, respectively.
EVENT_ROWS = tuple(flags(*triangle) for triangle in TRIANGLES)


def parity(word):
    return word.bit_count() % 2


def choices(triangle):
    p, m, d = triangle
    mask = flags(*triangle)
    target = 1 << EDGES.index(m)
    return tuple(
        target
        ^ (parity(r & p) << EDGES.index(p))
        ^ (parity(r & m) << EDGES.index(m))
        ^ (parity(r & d) << (6 + EDGES.index(d)))
        for r in range(16)
    ), mask


CONSTRAINTS = tuple(choices(triangle) for triangle in TRIANGLES)


def solutions(domains):
    """Propagate forced rectangles to a fixed point, then branch if necessary."""
    while all(domains):
        needed = []
        for domain in domains:
            common = 4095
            for index in domain:
                common &= EVENT_ROWS[index]
            needed.append(common)
        for i, edge in enumerate(EVENTS):
            bit = 1 << i
            words = [r for r, mask in enumerate(needed) if mask & bit]
            left = {r & edge for r in words}
            right = {r & ~edge for r in words}
            for a, b in product(left, right):
                needed[a | b] |= bit
        new = [
            [i for i in domain if EVENT_ROWS[i] & mask == mask]
            for domain, mask in zip(domains, needed, strict=True)
        ]
        if new == domains:
            break
        domains = new
    if not all(domains):
        return
    variable = [i for i, domain in enumerate(domains) if len(domain) > 1]
    if not variable:
        yield tuple(domain[0] for domain in domains)
        return
    i = min(variable, key=lambda j: len(domains[j]))
    for value in domains[i]:
        yield from solutions(domains[:i] + [[value]] + domains[i + 1 :])


def partitions(prefix=()):
    """Enumerate a superset of possible equalities of the seven magnitudes."""
    forbidden = ((), (0,), (1,), (0, 1), (0, 3), (0, 1, 2, 3), (1, 2, 5))
    if len(prefix) == 7:
        if set(prefix[3:5]) not in (set(prefix[1:3]), set(prefix[5:7])):
            yield prefix
        return
    for value in range(max(prefix, default=-1) + 2):
        if all(prefix[i] != value for i in forbidden[len(prefix)]):
            yield from partitions(prefix + (value,))


PARTITIONS = tuple(partitions())


def label(triangle, r, group):
    """The edge meeting the empty fourth group measures one occupied group."""
    p, m, d = triangle
    e = group | 8
    pos = parity(r)
    return {d: 0, p: 1, m: 2, 15 ^ d: 3 + pos, 15 ^ p: 5 + pos, 15 ^ m: 6 - pos}[e]


@cache
def allowable(group, labels):
    """Bit set of partitions with a translation-invariant equality test."""
    result = 0
    for i, partition in enumerate(PARTITIONS):
        values = [partition[x] for x in labels]
        if all(
            (values[0] == values[d]) == (values[r] == values[r ^ d])
            for d in range(1, 8)
            if not d & group
            for r in range(1, 8)
        ):
            result |= 1 << i
    return result


def compatible(selection):
    possible = (1 << len(PARTITIONS)) - 1
    for group in (1, 2, 4):
        labels = tuple(
            label(TRIANGLES[index], r, group) for r, index in enumerate(selection)
        )
        possible &= allowable(group, labels)
        if not possible:
            return False
    return True


def count(groups):
    rectangles = survivors = 0
    for assignment in range(4096):
        domains = [
            [
                i
                for i, (target, mask) in enumerate(CONSTRAINTS)
                if assignment & mask == target[r]
            ]
            for r in range(1 << groups)
        ]
        for selection in solutions(domains):
            rectangles += 1
            if groups == 4 or compatible(selection):
                survivors += 1
    return {"rectangles": rectangles, "survivors": survivors}


def main():
    result = {
        "triangles": len(TRIANGLES),
        "partitions": len(PARTITIONS),
        "four": count(4),
        "three": count(3),
    }
    print(json.dumps(result, indent=2))
    if result != {
        "triangles": 24,
        "partitions": 23,
        "four": {"rectangles": 0, "survivors": 0},
        "three": {"rectangles": 40896, "survivors": 0},
    }:
        raise AssertionError("Recheck the ordered triangle exclusion")


if __name__ == "__main__":
    main()
