"""Check spatial graph homology plus hexagon type on every simple six-vertex graph.

Every pair of disjoint cycles, subdivision of K5 or K3,3, and hexagonal cycle
in the graph is inventoried. Extra edges in the graph are allowed throughout.
Each Hamilton cycle retains its first vertex, traversal and Calvo curl.
"""

from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from check_six_vertex_28_invariants import k5_sign, triangle_link
from check_six_vertex_graph_census import graph_code, graphs, transform
from short_ring_motion_name import hexagon_class
from six_vertex_ring_motion import V, component_labels, gale_catalogue, realize


from six_vertex_subgraph_profile import (
    features,
    simon,
    profile,
    triangle_link as direct_link,
)


def signatures():
    catalogue = gale_catalogue()
    readers = {kind: {} for kind in ("K5", "link", "simon", "sub5", "cycle")}
    names = {
        ("unknot", 0): 0,
        ("left-trefoil", -1): 1,
        ("left-trefoil", 1): 2,
        ("right-trefoil", -1): 3,
        ("right-trefoil", 1): 4,
    }
    for m, z in catalogue.items():
        xyz = realize(z)
        k = simon(xyz, mode="K5")
        assert k == k5_sign(xyz) and k in (-1, 1)
        readers["K5"][m] = int(k > 0)
        assert direct_link(xyz) == triangle_link(xyz)
        readers["link"][m] = 1 + triangle_link(xyz)
        readers["cycle"][m] = names[hexagon_class(xyz)]
        signed = simon(xyz)
        assert signed == simon(xyz, 19) and abs(signed) in (1, 3, 5)
        readers["simon"][m] = (signed + 5) // 2
        s = simon(xyz, mode="sub5")
        assert s == simon(xyz, 19, mode="sub5") and abs(s) in (1, 3, 5)
        readers["sub5"][m] = (s + 5) // 2
    out = dict.fromkeys(catalogue, 0)
    pick = []
    for k, (kind, es, order) in enumerate(features()):
        shift = 3 * k
        act = transform(order)
        pick.append((kind, es, 7 << shift))
        for m in catalogue:
            out[m] |= readers[kind][act(m)] << shift
    assert len(pick) == 6 + 10 + 10 + 60 + 60
    return pick, out


def census():
    # Two different graphs on the same six points show why both Kuratowski
    # types are needed, even when every hexagonal cycle is an unknot.
    p = [(i, i * i, i**3) for i in V]
    for kind, sign in (("simon", -1), ("sub5", 1)):
        es = next(edges for k, edges, o in features() if (k, o) == (kind, V))
        for negate in (False, True):
            q = [(-x, y, z) if negate else (x, y, z) for x, y, z in p]
            slug = "k33-moment" if kind == "simon" else "subdivided-k5-moment"
            file = slug + ("-mirror" if negate else "") + ".json"
            r = json.loads(
                (ROOT / "docs/papers/data/six-vertex-motion" / file).read_text()
            )
            assert list(map(tuple, r["xyz"])) == q and set(map(tuple, r["edges"])) == es
            rows = profile(q, es)["readings"]
            assert [v for k, o, v in rows if k == "cycle"] == [("unknot", 0)] * 6
            assert [(k, v) for k, o, v in rows if k != "cycle"] == [
                (kind, -sign if negate else sign)
            ]
    # All-coplanar convex hexagon exercises the exact perturbation at an endpoint.
    convex = [(0, 0, 0), (2, 0, 0), (3, 1, 0), (2, 2, 0), (0, 2, 0), (-1, 1, 0)]
    cycle = [(i, (i + 1) % 6) for i in V]
    assert profile(convex, cycle)["readings"] == [("cycle", tuple(V), ("unknot", 0))]
    try:
        profile(convex, [(0, 1), (1, 4), (0, 3)])
    except ValueError:
        pass
    else:
        raise AssertionError("crossing edges accepted")
    pick, full = signatures()
    exceptions = []
    for graph, edges, _ in graphs():
        enabled = sum(s for _, es, s in pick if es <= edges)
        labels = component_labels(edges, frozenset())
        mapping = {}
        for m, ref in labels.items():
            f = full[m] & enabled
            if ref in mapping:
                assert f == mapping[ref], "feature changed during a permitted motion"
            else:
                mapping[ref] = f
        assert len(set(mapping.values())) == len(mapping), (
            "four families collide",
            graph_code(graph),
        )
        no_simon = enabled & ~sum(s for kind, _, s in pick if kind in ("simon", "sub5"))
        n = len({v & no_simon for v in mapping.values()})
        if n != len(mapping):
            exceptions.append((graph_code(graph), len(edges), len(mapping), n))
    assert sorted(exceptions) == sorted(
        [
            ("EFz_", 9, 26, 25),
            ("EFzg", 10, 26, 25),
            ("EFzw", 11, 26, 25),
            ("EJ~o", 11, 26, 25),
            ("ENzg", 11, 44, 43),
            ("EF~w", 12, 26, 25),
            ("ENzw", 12, 62, 61),
            ("E]~w", 13, 106, 105),
        ]
    )
    print(
        "All four families together recover every labelled component on all 156 graph types."
    )
    print(
        "Graph types with a collision when the Simon invariant is omitted:",
        len(exceptions),
    )
    for e in sorted(exceptions, key=lambda x: (x[1], x[0])):
        print(*e)
    return exceptions


if __name__ == "__main__":
    census()
