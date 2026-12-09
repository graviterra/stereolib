"""Compare six-point signs to Finschi's OT(6,4) and K6 to Huh and Jeon's dichotomy.

Pass the locally saved public OT(6,4) catalogue page. Its four header rows give
the basis-column order. No web call is made by this script.
"""

import argparse
import re
import sys
from collections import Counter
from html.parser import HTMLParser
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from six_vertex_ring_motion import (
    QUADS,
    V,
    component_labels,
    gale_catalogue,
    parity,
    realize,
    wall_neighbors,
)
from six_vertex_subgraph_profile import profile


class PreformattedText(HTMLParser):
    def __init__(self):
        super().__init__()
        self.inside = False
        self.parts = []

    def handle_starttag(self, tag, attrs):
        if tag in ("pre", "tt"):
            self.inside = True

    def handle_endtag(self, tag):
        if tag in ("pre", "tt"):
            self.inside = False

    def handle_data(self, data):
        if self.inside:
            self.parts.append(data)


def catalogue_orbits(html):
    parser = PreformattedText()
    parser.feed(html)
    text = "\n".join(parser.parts)
    headers = re.findall(r"^\s*([1-6]{15})\s*$", text, re.MULTILINE)
    assert len(headers) == 4
    columns = [tuple(int(x) - 1 for x in basis) for basis in zip(*headers)]
    assert set(columns) == set(QUADS)
    entries = re.findall(r"OT\(6,4,\s*(\d+)\)\s*=\s*([-+0]{15})", text)
    assert len(entries) == 55 and len({int(i) for i, _ in entries}) == 55
    orbits = [set(), set()]
    for row, word in entries:
        zero_count = word.count("0")
        if zero_count > 1:
            continue
        signs = dict(zip(columns, ({"-": -1, "+": 1, "0": 0}[c] for c in word)))
        orbit = set()
        for p in permutations(V):
            ordered = [tuple(p[i] for i in q) for q in QUADS]
            s = [parity(q) * signs[tuple(sorted(q))] for q in ordered]
            for h in (1, -1):
                mask = sum(1 << i for i, x in enumerate(s) if h * x > 0)
                orbit.add((mask, s.index(0)) if zero_count else mask)
        assert orbit.isdisjoint(orbits[zero_count]), row
        orbits[zero_count].update(orbit)
        print(f"OT(6,4,{row}): {len(orbit)} oriented labelled signs")
    return orbits


def main(path):
    uniform, walls = catalogue_orbits(path.read_text(encoding="utf-8"))
    catalogue = gale_catalogue()
    assert uniform == set(catalogue) and len(uniform) == 3120
    assert walls == {
        (m, i) for m, adj in wall_neighbors().items() for i, n, _ in adj if m < n
    }
    assert len(walls) == 9000
    print("Exact agreement for all 3,120 uniform cases and all 9,000 simple walls.")
    edges = frozenset(combinations(V, 2))
    tally = Counter()
    descriptors = set()
    for m in set(component_labels(edges, frozenset()).values()):
        rows = profile(realize(catalogue[m]), edges)["readings"]
        links = sum(kind == "link" and val != 0 for kind, _, val in rows)
        knots = sum(kind == "cycle" and val[0] != "unknot" for kind, _, val in rows)
        assert (links, knots) in ((1, 0), (3, 1))
        deciding = [
            (kind, order, value)
            for kind, order, value in rows
            if (knots and kind == "cycle" and value[0] != "unknot")
            or (not knots and kind == "link" and value != 0)
        ]
        assert len(deciding) == 1 and deciding[0] not in descriptors
        descriptors.add(deciding[0])
        tally[links, knots] += 1
    assert len(descriptors) == 260 and tally == {(1, 0): 20, (3, 1): 240}
    print("K6 labelled components by (Hopf links, trefoils):", sorted(tally.items()))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("catalogue_html", type=Path)
    main(ap.parse_args().catalogue_html)
