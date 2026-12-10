"""Count strict Rule 2 sites in dodecahedrane for every carbon-13 placement.

A placement is an indexed set of cage carbons. At each vertex the three carbon
ports form a faithful S3 under the uncoloured stabilizer. With carbon isotopes
as colours, the fresh port-equality criterion therefore makes this site strict
exactly when the coloured stabilizer fixes no nonidentity element at this root.
The fourth port is hydrogen. Chirality refers to the ideal convex cage.
"""
import argparse
from array import array
from collections import Counter
import csv
from itertools import combinations
from math import comb
from pathlib import Path

from rdkit import Chem

from check_cage_isotope_activation import cage, dodecahedron
from constitutional_port_tie import port_equality


N = 20
ID = tuple(range(N))
FULL = (1 << N) - 1


def bits(items):
    return sum(1 << i for i in items)


def vertices(mask):
    return tuple(i for i in ID if mask & (1 << i))


def orbits(generators):
    todo = set(ID)
    parts = []
    while todo:
        start = todo.pop()
        part = [start]
        for x in part:
            for g in generators:
                if g[x] in todo:
                    todo.remove(g[x])
                    part.append(g[x])
        parts.append(bits(part))
    return parts


def invariant_sets(parts):
    masks = [0]
    for part in parts:
        masks += [part | x for x in masks]
    return masks


def cycle_start(face):
    i = face.index(min(face))
    return face[i:] + face[:i]


def face_edges(face):
    return set(zip(face, face[1:] + face[:1]))


def oriented_surface(edges):
    """Orient all 12 pentagonal faces by opposite traversal of every shared edge."""
    adjacent = [set() for _ in ID]
    for i, j in edges:
        adjacent[i].add(j)
        adjacent[j].add(i)
    paths = [(i,) for i in ID]
    for _ in range(4):
        paths = [p + (j,) for p in paths for j in adjacent[p[-1]] if j not in p]
    faces = {min(cycle_start(p), cycle_start(p[::-1])) for p in paths if p[0] in adjacent[p[-1]]}
    assert len(faces) == 12
    done = {min(faces)}
    used = face_edges(min(faces))
    pending = faces - done
    while pending:
        for face in sorted(pending):
            reverse = cycle_start(face[::-1])
            if not (face_edges(face) | face_edges(reverse)) & used:
                continue
            orientation = reverse if face_edges(face) & used else face
            assert not face_edges(orientation) & used
            used.update(face_edges(orientation))
            done.add(orientation)
            pending.remove(face)
            break
        else:
            raise AssertionError("Disconnected face adjacency")
    assert used == set(edges) | {(b, a) for a, b in edges}
    return done


def reverse_orientation(group, edges):
    # Orientation on the boundary of a convex polyhedron changes exactly under
    # an improper spatial symmetry. The globally coherent face orientations
    # compute that sign using only integers, including for maps without fixed vertices.
    faces = oriented_surface(edges)
    improper = set()
    for p in group:
        images = {cycle_start(tuple(p[i] for i in f)) for f in faces}
        if images != faces:
            assert {cycle_start(f[::-1]) for f in images} == faces
            improper.add(p)
    assert len(improper) == 60
    return improper


def inventory(group, improper):
    blocked = array('I', [0]) * (1 << N)
    achiral = bytearray(1 << N)
    for p in group:
        if p == ID:
            continue
        fixed = bits(i for i in ID if p[i] == i)
        for mark in invariant_sets(orbits([p])):
            blocked[mark] |= fixed
            if p in improper:
                achiral[mark] = 1
    return blocked, achiral


def fixed_polynomial(generators):
    # A subset fixed by every generator is a union of its subgroup's orbits.
    coeff = [1] + [0] * N
    for part in orbits(generators):
        d = part.bit_count()
        for k in range(N, d-1, -1):
            coeff[k] += coeff[k-d]
    return coeff


def independent_site_totals(group):
    stab = [p for p in group if p[0] == 0]
    transpositions = [p for p in stab if p != ID and all(p[p[i]] == i for i in ID)]
    cycles = [p for p in stab if p != ID and p not in transpositions]
    assert (len(stab), len(transpositions), len(cycles)) == (6, 3, 2)
    # Nontrivial subgroups contain one of the three C2's or the unique C3.
    # Any two of these four subgroups generate S3. Inclusion-exclusion gives
    # the coefficient +3 on subsets invariant under the entire site stabilizer.
    trans = [fixed_polynomial([t]) for t in transpositions]
    three = fixed_polynomial([cycles[0]])
    all_six = fixed_polynomial(stab)
    return [N * (comb(N, k) - sum(c[k] for c in trans) - three[k] + 3*all_six[k])
            for k in range(N+1)]


def direct_stabilizer(group, marked):
    return [p for p in group if all(p[i] in marked for i in marked)]


def short_placements(group, improper, graph, blocked, achiral):
    rows = []
    for k in range(4):
        for subset in combinations(ID, k):
            mark = bits(subset)
            stabilizer = direct_stabilizer(group, set(subset))
            # Independent direct check using the three actual incident ports.
            strict = []
            for i in ID:
                ports = [a.GetIdx() for a in graph.GetAtomWithIdx(i).GetNeighbors()]
                if not any(p[i] == i and any(p[j] != j for j in ports) for p in stabilizer):
                    strict.append(i)
            assert bits(strict) == FULL ^ blocked[mark]
            assert bool(improper.intersection(stabilizer)) == bool(achiral[mark])
            if k == 2:
                d = len(Chem.GetShortestPath(graph, *subset))-1
                assert (d == 3) == (len(strict) == N)
                if d == 3:
                    assert len(stabilizer) == 2 and not improper.intersection(stabilizer)
                    assert any(p[subset[0]] == subset[1] for p in stabilizer)
            rows.append((k, subset, tuple(strict), bool(achiral[mark])))
    return rows


def check_antipodal(group, improper, graph, blocked, achiral):
    antipodes = tuple(next(j for j in ID if i != j and len(Chem.GetShortestPath(graph, i, j)) == 6)
                      for i in ID)
    assert antipodes in improper
    for p in improper:
        if any(p[i] == i for i in ID):
            continue
        power = ID
        for _ in range(10):
            power = tuple(p[power[i]] for i in ID)
            if power == antipodes:
                break
        else:
            raise AssertionError("Improper symmetry neither fixes a site nor generates inversion")
    parts = orbits([antipodes])
    assert len(parts) == 10 and all(c.bit_count() == 2 for c in parts)
    counts = Counter()
    for mask in invariant_sets(parts):
        st = direct_stabilizer(group, set(vertices(mask)))
        if all(p == ID or all(p[i] != i for i in ID) for p in st):
            counts[mask.bit_count(), len(st)] += 1
            assert achiral[mask] and not blocked[mask]
    assert counts == {(8, 2): 120, (10, 2): 120, (12, 2): 120}
    assert sum(counts.values()) == sum(a and not b for a, b in zip(achiral, blocked))
    return counts


def check_molecular_examples(group, graph, frame, edges, blocked, achiral):
    examples = ([0, 3], [1, 2, 3, 4, 5, 6, 11, 14], [0, 2, 3, 4, 5, 7, 11, 14])
    eight_orbits = []
    for labels in examples:
        molecule = Chem.Mol(frame)
        for i in labels:
            molecule.GetAtomWithIdx(i).SetIsotope(13)
        for i in ID:
            ports = [a.GetIdx() for a in graph.GetAtomWithIdx(i).GetNeighbors()]
            assert all(not port_equality(molecule, i, pair, isotopes=True).tie
                       for pair in combinations(ports, 2))
        if len(labels) == 8:
            orbit = {bits(p[i] for i in labels) for p in group}
            assert len(orbit) == 60 and all(achiral[m] and not blocked[m] for m in orbit)
            eight_orbits.append(orbit)
    assert eight_orbits[0].isdisjoint(eight_orbits[1])
    assert [sum(i in labels and j in labels for i, j in edges) for labels in examples[1:]] == [4, 2]


def write_table(path, header, rows):
    if path:
        with path.open('w', newline='') as out:
            writer = csv.writer(out, delimiter='\t', lineterminator='\n')
            writer.writerow(header)
            writer.writerows(rows)


def study():
    points, edges = dodecahedron()
    graph, frame = cage(points, edges)
    group = graph.GetSubstructMatches(graph, uniquify=False, maxMatches=121)
    assert len(group) == 120 and len({p[0] for p in group}) == N
    for i in ID:
        ports = tuple(a.GetIdx() for a in graph.GetAtomWithIdx(i).GetNeighbors())
        assert len({tuple(p[j] for j in ports) for p in group if p[i] == i}) == 6
    improper = reverse_orientation(group, edges)
    blocked, achiral = inventory(group, improper)
    spectrum = Counter((m.bit_count(), N-b.bit_count(), bool(a))
                       for m, (b, a) in enumerate(zip(blocked, achiral)))
    totals = independent_site_totals(group)
    for k in range(N+1):
        assert sum(v for (n, _, _), v in spectrum.items() if n == k) == comb(N, k)
        assert sum(s*v for (n, s, _), v in spectrum.items() if n == k) == totals[k]
    assert all(spectrum[N-k, s, a] == v for (k, s, a), v in spectrum.items())
    rows = short_placements(group, improper, graph, blocked, achiral)
    check_antipodal(group, improper, graph, blocked, achiral)
    check_molecular_examples(group, graph, frame, edges, blocked, achiral)
    assert min(k for k, s, _ in spectrum if s == N) == 2
    return rows, spectrum, totals


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--placements", type=Path, help="one row per indexed placement of 0–3 labels")
    parser.add_argument("--spectrum", type=Path, help="counts at every enrichment level")
    args = parser.parse_args()
    rows, spectrum, totals = study()
    write_table(args.placements, ("labels", "marked_vertices", "strict_vertices", "achiral"),
                ((k, ','.join(map(str, m)), ','.join(map(str, s)), int(a)) for k, m, s, a in rows))
    write_table(args.spectrum, ("labels", "strict_sites", "achiral", "placements"),
                ((*key[:2], int(key[2]), count) for key, count in sorted(spectrum.items())))
    print("labels\tstrict_site_incidences\tall_strict_chiral\tall_strict_achiral")
    for k, total in enumerate(totals):
        print(k, total, spectrum[k, N, False], spectrum[k, N, True], sep='\t')
