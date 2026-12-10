"""Replay cage-tree Rule 1a carrier comparisons and two Rule 4b projections."""

import sys
from collections import Counter, defaultdict
from itertools import combinations, pairwise
from pathlib import Path
from typing import NamedTuple

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_occurrence_priority import directed_components, retained_tree
from check_cage_tree_rankings import grouped_key, molecule
from polycyclic_alkene_priority import _compare


class Visit(NamedTuple):
    path: tuple
    hand: str


def physical_paths(start, root, adj, sites):
    """Enumerate simple physical paths independently of ring-closure expansion."""
    paths = set()
    stack = [(root, start)]
    while stack:
        path = stack.pop()
        v = path[-1]
        if v in sites:
            paths.add(path)
        stack.extend(path + (w,) for w in adj[v] if w not in path)
    return paths


def project(top, tree, hands, ref):
    """Keep donor columns and their parent groups; sort higher child readings first."""

    def rows(node):
        first, second = "", ""
        if node in hands:
            visit = hands[node]
            bit = str(int(visit.hand == ref))
            if any(q in hands for q in visit.path[:-1]):
                second = bit
            else:
                first = bit
        children = sorted((rows(q) for q in tree[node][1:]), reverse=True)
        return (
            first + "".join(a for a, _ in children),
            second + "".join(b for _, b in children),
        )

    return rows(top)


def compare(a, b):
    return (a > b) - (a < b)


def replay(left, right, full):
    height = len(left).bit_length() - 1
    first = 5 if height == 0 else 6 + 2 * height
    second = first + 4
    mol = Chem.AddHs(molecule(left, right, cis=True))
    z = [a.GetAtomicNum() for a in mol.GetAtoms()]
    adj = [tuple(w.GetIdx() for w in a.GetNeighbors()) for a in mol.GetAtoms()]
    root, partner = 3, 1
    starts = [w for w in adj[root] if w != partner]
    sites = {
        v
        for v in range(len(z))
        if z[v] == 6 and sorted(z[w] for w in adj[v]) == [1, 6, 6, 9]
    }
    assert len(sites) == 4 * len(left)
    atoms, tree, real, marks, masses, depths, _ = retained_tree(
        root,
        z,
        adj,
        {(root, partner): 1, (partner, root): 1},
        [0] * len(z),
        {},
        8000,
        ValueError,
        core_partner=partner if full else None,
    )
    facing, _, branches, labels, origins, _ = directed_components(
        atoms, tree, marks, masses, z
    )
    zero = [0] * len(labels)
    # Truncating at sphere s means the carrier itself plus s-1 refinements.
    rank = {s: _compare(labels, zero, branches, None, s - 1) for s in (2, 3, 4, 5)}
    prior = _compare(labels, origins, branches, None, 2 * max(depths))
    tops = [next(q for q in tree[0] if atoms[q] == w and real[q]) for w in starts]
    hands = {}
    ranked_paths = defaultdict(set)
    for node, v in enumerate(atoms):
        if v not in sites or not real[node]:
            continue
        depth = depths[node]
        assert depth in (first, second)
        ports = {atoms[q]: facing[node, q] for q in tree[node]}
        inward = atoms[tree[node][0]]
        (carbon,) = [w for w in adj[v] if z[w] == 6 and w != inward]
        sphere = 5 if depth == first else 3
        a, b = ports[inward], ports[carbon]
        assert (
            rank[sphere - 1][a] == rank[sphere - 1][b]
            and rank[sphere][a] > rank[sphere][b]
        )
        ordered = [rank[sphere][ports[w]] for w in adj[v]]
        assert len(set(ordered)) == 4
        assert [z[w] for _, w in sorted(zip(ordered, adj[v]), reverse=True)] == [
            9,
            6,
            6,
            1,
        ]
        odd = sum(a < b for a, b in combinations(ordered, 2)) % 2
        tag = mol.GetAtomWithIdx(v).GetChiralTag()
        assert tag in (
            Chem.ChiralType.CHI_TETRAHEDRAL_CCW,
            Chem.ChiralType.CHI_TETRAHEDRAL_CW,
        )
        path = [node]
        while path[-1]:
            path.append(tree[path[-1]][0])
        path = tuple(reversed(path))
        ranked_paths[depth].add(tuple(prior[facing[p, q]] for p, q in pairwise(path)))
        hands[node] = Visit(
            path, "R" if (tag == Chem.ChiralType.CHI_TETRAHEDRAL_CW) != odd else "S"
        )
    assert set(ranked_paths) == {first, second} and all(
        len(w) == 1 for w in ranked_paths.values()
    )
    assert len(hands) == 16 * len(left)
    projected = []
    histograms = []
    leaf_rows = {"1": ("1100", "0011"), "0": ("1010", "1010")}
    for word, top in zip((left, right), tops, strict=True):
        visits = [v for v in hands.values() if v.path[1] == top]
        paths = {tuple(atoms[q] for q in visit.path) for visit in visits}
        assert len(paths) == len(visits) and paths == physical_paths(
            atoms[top], root, adj, sites
        )
        hist = Counter()
        prefixes = Counter()
        for path, hand in visits:
            if depths[path[-1]] == second:
                prefix = path[first]
                assert prefix in hands and atoms[prefix] != atoms[path[-1]]
                assert [q for q in path if q in hands] == [prefix, path[-1]]
                hist[hands[prefix].hand + hand] += 1
                prefixes[prefix] += 1
        assert prefixes == Counter(
            {p[-1]: 1 for p, _ in visits if depths[p[-1]] == first}
        )
        counts = tuple(hist[pair] for pair in ("RR", "RS", "SR", "SS"))
        m, h = 2 * word.count("0"), 2 * word.count("1")
        assert counts == (m, h, h, m)
        histograms.append(counts)
        for ref in ("R", "S"):
            grouped = project(top, tree, hands, ref)
            bits = grouped_key(word)
            assert grouped == tuple(
                "".join(leaf_rows[bit][col] for bit in bits) for col in (0, 1)
            )
            pairs = sorted(
                ((a == ref, b == ref) for (a, b), n in hist.items() for _ in range(n)),
                reverse=True,
            )
            pooled = tuple(
                "".join(str(int(x)) for x in col) for col in zip(*pairs, strict=True)
            )
            if ref == "R":
                projected.append((grouped, pooled))
            else:
                assert projected[-1] == (grouped, pooled)
    signs = tuple(compare(a, b) for a, b in zip(*projected, strict=True))
    assert signs == (
        compare(grouped_key(left), grouped_key(right)),
        compare(left.count("0"), right.count("0")),
    )
    # Count every unmarked or duplicate occurrence at the two donor depths separately.
    nondonors = tuple(
        sum(d == depth and i not in hands for i, d in enumerate(depths))
        for depth in (first, second)
    )
    assert nondonors == (16 * len(left), 40 * len(left))
    return first, second, nondonors, histograms, signs


def main():
    print("Rule 1a F > inward C > outward C > H at every real CH(F) visit.")
    print(
        "The two carbons first differ at local sphere 5 (first visit) or 3 (second visit)."
    )
    print(
        "left right copies first second non_donors(first,second) RR,RS,SR,SS(left/right) grouped pooled"
    )
    for left, right in (
        ("0", "1"),
        ("01", "10"),
        ("00", "01"),
        ("0011", "0101"),
        ("00000011", "00010101"),
    ):
        for full in (False, True):
            first, second, others, hist, signs = replay(left, right, full)
            print(
                left,
                right,
                "full" if full else "suppressed",
                first,
                second,
                ",".join(map(str, others)),
                "/".join(",".join(map(str, row)) for row in hist),
                *signs,
            )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
