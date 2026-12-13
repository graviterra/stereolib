"""Compare grouped glycan readings with explicit bond cuts.

For every connected assignment on up to four labelled residues, expand
the complete heavy-atom graph independently. Compare its generic cut
family with the residue construction. Also check the original archived
glucan structures and the beta-cyclodextrin host, using all geometric
directions of the actual coordinates and the supplied atom charts.
"""

import argparse
import json
import sys
from itertools import combinations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from glycan_view_panels import design, reduction
from stereo_all_views import Framework, bits, regions, structural_differences


def expanded(n, links):
    # First 5n are the sites in residue order. Ring oxygens follow.
    # Give each unused terminal its oxygen and C5 its intervening C6.
    edges = []
    donor = {a for a, _, _ in links}
    source = {(b, min(5, s)): a for a, b, s in links}
    new = 6 * n
    for i in range(n):
        row = [5 * i + j for j in range(5)] + [5 * n + i]
        edges.extend([a, b] for a, b in zip(row, row[1:] + row[:1], strict=True))
        for c in range(1, 6):
            if c == 1 and i in donor:
                continue
            x = 5 * i + c - 1
            for _ in range(2 if c == 5 else 1):
                edges.append([x, new])
                x = new
                new += 1
            if (i, c) in source:
                edges.append([x, 5 * source[i, c]])
    # Moment-curve coordinates are used only to specify noncoplanar
    # local frames. The cut enumeration is purely graph theoretic.
    return Framework(
        {
            "xyz": [[v, v**2, v**3] for v in range(new)],
            "edges": edges,
            "sites": list(range(5 * n)),
        }
    )


def check(n, links):
    free, bridges, diffs = reduction(n, links)
    assert diffs == structural_differences(expanded(n, links))
    f = free.bit_count()
    b = len(bridges)
    rows = design(n, links)["readings"]
    sizes = {name: len(q) for name, q in rows.items()}
    assert sizes == {
        "individual": 5 * n - 2 * len(links),
        "individual_or_pair": 1 + (f + 1) // 2,
        "parities": 2 if b == 0 and n > 1 else 1 + max(2, b.bit_length()),
    }
    assert all(len(q) in (1, 2) for q in rows["individual_or_pair"])
    return sizes


def all_small():
    results = {}
    for n in range(1, 5):
        counts = [0, 0]
        choices = [
            [None] + [(j, k) for j in range(n) if j != i for k in (2, 3, 4, 6)]
            for i in range(n)
        ]
        for options in product(*choices):
            if options.count(None) > 1:
                continue
            links = [[i, *a] for i, a in enumerate(options) if a is not None]
            if len({(b, k) for _, b, k in links}) != len(links):
                continue
            reach = {0}
            for _ in range(n):
                for a, b, _ in links:
                    if a in reach or b in reach:
                        reach.update((a, b))
            if len(reach) < n:
                continue
            check(n, links)
            counts[len(links) == n] += 1
        results[str(n)] = {"trees": counts[0], "unicyclic": counts[1]}
    return results


def stress():
    rng = Random(9381)
    for j in range(80):
        n = rng.randrange(5, 20)
        slots = [(0, s) for s in (2, 3, 4, 6)]
        links = []
        for i in range(1, n):
            a = slots.pop(rng.randrange(len(slots)))
            links.append([i, *a])
            slots.extend((i, s) for s in (2, 3, 4, 6))
        if j % 2:
            links.append([0, *rng.choice([s for s in slots if s[0]])])
        check(n, links)
    # A residue with no available branch.
    check(6, [[0, 1, 4], [2, 0, 2], [3, 0, 3], [4, 0, 4], [5, 0, 6]])
    for n, links in [
        (0, []),
        (2, [[0, 0, 2]]),
        (2, [[0, 1, 5]]),
        (3, [[0, 1, 2], [2, 1, 2]]),
        (3, [[0, 1, 2], [0, 2, 2]]),
        (3, [[0, 1, 3], [1, 0, 6]]),
    ]:
        try:
            design(n, links)
        except ValueError:
            continue
        raise AssertionError("invalid example accepted")


def chemistry(cif):
    from check_all_view_molecules import HASHES, crystal, glucan

    cases = {}
    for name in HASHES:
        _, f, h, links, labels, _ = glucan(name)
        links = [[i, *r] for i, r in enumerate(links, 1)]
        mapping = {u: 5 * (r - 1) + s - 1 for u, (r, s) in labels.items()}
        cases[name] = (len(links) + 1, links, mapping, [f, h])
    host = dict(crystal(cif))["cyclodextrin-host"]
    # Major sites are enumerated by the same C1-rooted walk as crystal().
    # Recover the site numbers directly from the archived CIF.
    from check_all_view_molecules import host_labels

    names = host_labels(cif)
    frame = Framework(host)
    mapping = {
        i: 5 * ((int(names[i][1:]) - 1) // 6) + (int(names[i][1:]) - 1) % 6
        for i in frame.sites
    }
    assert sorted(mapping.values()) == list(range(35))
    # Determine actual donor/acceptor directions from the observed oxygen bridges.
    links = []
    for i in frame.sites:
        if mapping[i] % 5 != 0:
            continue
        for o, _ in frame.adj[i]:
            if names[o][0] != "O":
                continue
            for y, _ in frame.adj[o]:
                if y in mapping and mapping[y] // 5 != mapping[i] // 5:
                    assert mapping[y] % 5 == 3
                    links.append([mapping[i] // 5, mapping[y] // 5, 4])
    assert len(links) == 7
    cases["cyclodextrin-host"] = (7, links, mapping, [host])
    results = {}
    for name, (n, links, mapping, models) in cases.items():
        expected = reduction(n, links)[2]
        for data in models:
            fw = Framework(data)
            assert set(fw.sites) == set(mapping)
            diffs = {0}
            for reg in regions(fw):
                diffs.update(
                    (u ^ v) & fw.site_mask for u, v in combinations(reg.signs, 2)
                )
            got = {sum(1 << mapping[v] for v in bits(m)) for m in diffs}
            assert got == expected
        results[name] = {
            "input": {"residues": n, "links": links},
            "output": design(n, links),
        }
    return results


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cif", type=Path)
    args = parser.parse_args()
    stress()
    print(
        json.dumps({"small": all_small(), "molecules": chemistry(args.cif)}, indent=2)
    )
