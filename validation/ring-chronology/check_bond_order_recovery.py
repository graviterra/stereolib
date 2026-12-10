"""Read back every admissible integral bond assignment on the connected six-carbon census."""
from collections import Counter
import csv
from pathlib import Path
import sys

from check_cactus_port_inverse import scaffold

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from localized_bond_recovery import measuring_edges, recover_orders


def assignments(edges, capacities, partial):
    if len(partial) == len(edges):
        yield tuple(partial)
        return
    u, v = edges[len(partial)]
    for extra in range(min(2, capacities[u], capacities[v]) + 1):
        capacities[u] -= extra
        capacities[v] -= extra
        partial.append(extra)
        yield from assignments(edges, capacities, partial)
        partial.pop()
        capacities[u] += extra
        capacities[v] += extra


def check(elements, edges, values, readings):
    observed = [Counter() for _ in elements]
    for (u, v), x in zip(edges, values, strict=True):
        observed[u][elements[v]] += x
        observed[v][elements[u]] += x
    original = {e: x + 1 for e, x in zip(edges, values, strict=True)}
    given = {e: original[e] for e in readings}
    decoded = recover_orders(elements, edges, observed, given)
    assert decoded == original
    return tuple(tuple(sorted(c.items())) for c in observed)


def run():
    counts = Counter()
    with (ROOT/"docs/papers/data/six-vertex-motion/census.tsv").open() as inp:
        for row in csv.DictReader(inp, delimiter="\t"):
            if row["connected"] == "0" or "5" in row["degrees_sorted"]:
                continue
            edges = sorted(scaffold(row["graph6"]))
            degree = [sum(i in e for e in edges) for i in range(6)]
            for elements in ((6,)*6, (6, 7, 8, 6, 7, 8)):
                capacity = [{6: 4, 7: 3, 8: 2}[z] - d for z, d in zip(elements, degree)]
                if min(capacity) < 0:
                    continue
                read = measuring_edges(elements, edges)
                signatures = Counter(check(elements, edges, values, read)
                                     for values in assignments(edges, capacity, []))
                counts["assignments"] += sum(signatures.values())
                counts["inventories"] += len(signatures)
                counts["ambiguous inventories"] += sum(c > 1 for c in signatures.values())
    for size in (7, 8):
        edges = sorted({tuple(sorted((i, (i+1) % size))) for i in range(size)})
        assert len(measuring_edges([6]*size, edges)) == int(size % 2 == 0)
    print(dict(counts))
    assert counts == {"assignments": 1383, "inventories": 1277, "ambiguous inventories": 90}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run()
