"""Count binary isotope patterns on a connected cubic CH skeleton.

At a carbon v, the hydrogen port differs from its three carbon ports. In the
saturated fresh-root constitutional and zero-duplicate-mass model, two carbon
ports tie exactly when a colour-preserving graph automorphism fixes v and
takes one to the other. The attached hydrogens extend any such carbon map
uniquely. A port-component exchange after root deletion extends by identity
on any unselected components. The root's own isotope is immaterial to a map
that fixes it.

Thus v is strict iff every member of the coloured stabilizer fixing v fixes
all its neighbours. Globally this simplifies: any nonidentity permutation
with a fixed vertex has an edge from its nonempty proper fixed set to its
complement (connectedness). At that edge's fixed endpoint a port moves.
Hence all sites are strict iff the coloured group acts freely on vertices.
In particular its order divides both the mark count and the vertex count.

The default example is the truncated tetrahedron. Vertices (i,j), i != j,
are ordered pairs of the original four tetrahedral corners. Three vertices
with a common first coordinate form a triangle. Each (i,j) also joins (j,i).
These are the only triangles, so every automorphism permutes the four
triangles and the unique edges joining each pair determine all vertex images.
Every corner permutation works. Its spatial determinant on the ideal cage
is its sign, inherited from the regular tetrahedron.
"""
import argparse
from collections import Counter
from itertools import permutations
import json
from math import comb


def truncated_tetrahedron():
    """Return carbon neighbours, the full S4 action, and its improper elements."""
    vertices = tuple(permutations(range(4), 2))
    index = {arc: v for v, arc in enumerate(vertices)}
    neighbors = tuple(tuple(w for w, (a, b) in enumerate(vertices)
                            if (i == a and j != b) or (i, j) == (b, a))
                      for i, j in vertices)
    group = []
    improper = set()
    for p in permutations(range(4)):
        image = tuple(index[p[i], p[j]] for i, j in vertices)
        group.append(image)
        if sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2:
            improper.add(image)
    return neighbors, tuple(group), improper


def _cycles(p):
    unseen = set(range(len(p)))
    parts = []
    while unseen:
        v = min(unseen)
        block = 0
        while v in unseen:
            unseen.remove(v)
            block |= 1 << v
            v = p[v]
        parts.append(block)
    return tuple(sorted(parts))


def _join(left, right):
    """Generate the least common coarsening of two partitions in bitmask form."""
    parts = list(left)
    for block in right:
        rest = []
        for part in parts:
            if part & block:
                block |= part
            else:
                rest.append(part)
        parts = [*rest, block]
    return tuple(sorted(parts))


def _refines(finer, coarser):
    return all(any(part & block == part for block in coarser) for part in finer)


def _fixed_coefficients(n, blocks):
    # A colouring constant on every block selects each entire block or none.
    coeff = [1] + [0] * n
    for block in blocks:
        size = block.bit_count()
        for k in range(n, size-1, -1):
            coeff[k] += coeff[k-size]
    return coeff


def placement_census(neighbors, group, improper=None):
    """Return indexed placement counts by (weight, number of strict sites, achiral).

    Supply the complete automorphism group as vertex-image tuples on 0..n-1.
    For a fixed geometry, supply its orientation-reversing isometries, expressed
    as vertex permutations. Leave improper=None for graph-only results (the
    third key is then None). An improper isometry must preserve the placement
    for the corresponding rigid isotope arrangement to be achiral.

    Generate all joins of permutation cycle partitions, i.e. all orbit
    partitions of subgroups. For any colouring, the join of all compatible
    partitions is the unique coarsest compatible one. Subtract already
    counted strictly coarser terms from each block-product polynomial.
    The group of a colouring assigned to P consists of precisely those
    permutations whose cycles refine P. Runtime depends on this partition
    family; the algorithm never iterates over all binary colourings.
    """
    n = len(neighbors)
    identity = tuple(range(n))
    cycles = {p: _cycles(p) for p in group}
    if identity not in cycles:
        raise ValueError("A complete cage group includes the identity")
    if improper is not None:
        improper = frozenset(improper)
    singletons = tuple(1 << v for v in range(n))
    partitions = {singletons}
    for generator in set(cycles.values()):
        partitions.update({_join(p, generator) for p in partitions})

    exact = {}
    counts = Counter()
    for parts in sorted(partitions, key=len):
        coeff = _fixed_coefficients(n, parts)
        for coarser, known in exact.items():
            if len(coarser) < len(parts) and _refines(parts, coarser):
                coeff = [a - b for a, b in zip(coeff, known)]
        if not any(coeff):
            continue
        exact[parts] = coeff
        stabilizer = [p for p, c in cycles.items() if _refines(c, parts)]
        tied = {v for p in stabilizer for v, ns in enumerate(neighbors)
                if p[v] == v and any(p[w] != w for w in ns)}
        achiral = None if improper is None else any(p in improper for p in stabilizer)
        for k, c in enumerate(coeff):
            if c:
                counts[k, n-len(tied), achiral] += c
    return counts


def main():
    parser = argparse.ArgumentParser(description="Count isotope placements on the truncated tetrahedron.")
    parser.add_argument("--distribution", action="store_true",
                        help="include the count at every strict-site count and isotope weight")
    args = parser.parse_args()
    neighbors, group, improper = truncated_tetrahedron()
    n = len(neighbors)
    counts = placement_census(neighbors, group, improper)
    report = {"carbon_indices": list(permutations(range(4), 2)), "group_order": len(group),
              "placements_by_carbon_13_count": [
                  {"carbon_13_count": k, "indexed_placements": comb(n, k),
                   "all_strict_chiral": counts[k, n, False],
                   "all_strict_achiral": counts[k, n, True]} for k in range(n+1)]}
    if args.distribution:
        report["distribution"] = [
            dict(carbon_13_count=k, strict_sites=s, achiral=a, indexed_placements=c)
            for (k, s, a), c in sorted(counts.items())]
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
