"""When do vertex or bond labels distinguish the mirrors of a subdivided K5?"""

from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from six_vertex_subgraph_profile import profile


def main():
    vertices = tuple(range(6))
    edges = (set(combinations(vertices[1:], 2)) - {(1, 2)}) | {(0, 1), (0, 2)}
    xyz = tuple((i, i**2, i**3) for i in vertices)
    mirror = tuple((-x, y, z) for x, y, z in xyz)

    def transport_edges(p, bonds):
        return frozenset(tuple(sorted((p[i], p[j]))) for i, j in bonds)

    autos = [p for p in permutations(vertices) if transport_edges(p, edges) == edges]
    assert len(autos) == 12
    original = profile(xyz, edges)
    assert sorted(kind for kind, _, _ in original["readings"]) == ["cycle"] * 6 + ["sub5"]
    assert [v for k, _, v in original["readings"] if k == "sub5"] == [1]
    assert all(v == ("unknot", 0) for k, _, v in original["readings"] if k == "cycle")
    reflecting = set()
    for p in autos:
        same = profile([mirror[i] for i in p], edges) == original
        odd = sum(i > j for i, j in combinations(p[1:], 2)) % 2
        assert same == bool(odd)
        if same:
            reflecting.add(p)

    def mirror_distinct(w):
        return not any(all(w[i] == w[p[i]] for i in vertices) for p in reflecting)

    for q in range(1, 5):
        tested = kept = 0
        for w in product(range(q), repeat=6):
            if w != min(tuple(w[i] for i in p) for p in autos):
                continue
            tested += 1
            separate = mirror_distinct(w)
            assert separate == (w[1] != w[2] and len(set(w[3:])) == 3)
            kept += separate
        assert tested == q * comb(q + 1, 2) * comb(q + 2, 3)
        assert kept == q * comb(q, 2) * comb(q, 3)
        print(f"{q} site labels: {kept} of {tested} patterns distinguish this mirror pair.")

    assert mirror_distinct((12, 13, 12, 12, 13, 14))
    for edge in edges:
        assert any(transport_edges(p, {edge}) == {edge} for p in reflecting)
    marked = {(1, 3), (3, 4)}
    assert all(transport_edges(p, marked) != marked for p in reflecting)
    print("No single marked bond distinguishes the mirrors. Marking 1–3 and 3–4 does.")


if __name__ == "__main__":
    main()
