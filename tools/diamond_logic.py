"""Count exact covers using only linked tetramethylcyclohexane records.

Each signed integer denotes a shared sign, negated for negative indices.
Variable 1 fixes the simultaneous mirror convention to 0. Bind the three
literals (a,b,c) to sites (a,b,a,c), in the cyclic ligand charts. Each
record has its own placement in the unshared-vacancy model. These are data
constraints between records, with no cross-record bonds or spatial contacts.
"""

import argparse
import json
from functools import lru_cache
from pathlib import Path

import exact_cover
from diamond_fit import embeddings, placements
from diamond_geometry import signs


def methyl_ring(n, sites):
    """Ring ordered previous, next, methyl (where present), implicit H last."""
    branches = {p: n + j for j, p in enumerate(sites)}
    if n < 3 or len(branches) != len(sites) or not set(sites) <= set(range(n)):
        raise ValueError("expected distinct ring positions")
    return [
        [(i - 1) % n, (i + 1) % n] + ([branches[i]] if i in branches else [])
        for i in range(n)
    ] + [[p] for p in sites]


@lru_cache(maxsize=1)
def library():
    """All placements, without assuming a Boolean gate or its multiplicity."""
    adj = methyl_ring(6, range(4))
    return tuple(
        (signs(x, adj)[:4], tuple(x))
        for x in embeddings(placements(adj, mode="unshared"))
    )


def circuit(problem):
    n, rows = exact_cover.masks(problem)
    count = len(rows) + 1
    gates = []
    columns = [[] for _ in range(n)]
    for i, m in enumerate(rows, 2):
        if not m:
            gates.append((1, -1, i))
        while m:
            b = m & -m
            columns[b.bit_length() - 1].append(i)
            m ^= b
    for col in columns:
        if not col:
            gates.append((1, 1, 1))
            continue
        a = col[0]
        for b in col[1:]:
            count += 1
            z = count
            # z = a OR b, then forbid a = b = 1
            gates.extend([(-a, z, 1), (-b, z, 1), (a, b, -z), (-a, -b, 1)])
            a = z
        gates.append((a, 1, 1))
    if not gates:
        gates.append((1, 1, -1))
    return count, gates


def allowed(gate):
    """Map one record to all possible underlying wire assignments."""
    for j, (s, _) in enumerate(library()):
        if s[0] != s[2]:
            continue
        vals = {1: 0}
        for lit, b in zip(gate, (s[0], s[1], s[3]), strict=True):
            bit = int(b) ^ (lit < 0)
            if vals.setdefault(abs(lit), bit) != bit:
                break
        else:
            yield j, vals


def linked_problem(count, gates):
    """One row per wire choice or record geometry, one column per incidence."""
    index = {}

    def key(k):
        return index.setdefault(k, len(index))

    wires = [[] for _ in range(count + 1)]
    subsets = []
    meanings = []
    for i, g in enumerate(gates):
        primary = key(("gate", i))
        slots = {u: key((i, u)) for u in sorted(set(map(abs, g)))}
        for u, j in slots.items():
            wires[u].append(j)
        for j, vals in allowed(g):
            subsets.append([primary] + [s for u, s in slots.items() if not vals[u]])
            meanings.append(("gate", i, j))
    for u in range(1, count + 1):
        primary = key(("wire", u))
        for b in range(1 if u == 1 else 2):
            subsets.append([primary] + (wires[u] if b else []))
            meanings.append(("wire", u, b))
    return {"universe": list(range(len(index))), "sets": subsets}, meanings


def join(gates):
    """Count record combinations, summing out variables after their last use."""
    last = {abs(lit): i for i, g in enumerate(gates) for lit in g}
    states = {0: (1, 0)}
    peak = 1
    active = 0
    for i, g in enumerate(gates):
        local = sum(1 << u for u in set(map(abs, g)))
        overlap = active & local
        active |= local
        for lit in g:
            if last[abs(lit)] == i:
                active &= ~(1 << abs(lit))
        nxt = {}
        for _, vals in allowed(g):
            mask = sum(b << u for u, b in vals.items())
            for key, (ways, example) in states.items():
                if (key ^ mask) & overlap:
                    continue
                child = (key | mask) & active
                total, _ = nxt.get(child, (0, 0))
                nxt[child] = (total + ways, example | mask)
        states = nxt
        peak = max(peak, len(states))
        if not states:
            return 0, None, peak
    ways, w = states[0]
    return ways, w, peak


def solve(problem, export=None, certify=False):
    count, gates = circuit(problem)
    ways, example, peak = join(gates)
    cover = records = None
    if example is not None:
        cover = [u - 2 for u in range(2, len(problem["sets"]) + 2) if example >> u & 1]
        exact_cover.verify(problem, {"cover": cover})
        records = []
        for g in gates:
            readings = "".join(
                str(((example >> abs(lit)) & 1) ^ (lit < 0))
                for lit in (g[0], g[1], g[0], g[2])
            )
            (j,) = [i for i, (s, _) in enumerate(library()) if s == readings]
            records.append(j)
    result = {
        "count": ways,
        "cover": cover,
        "rings": len(gates),
        "variables": count,
        "peak_states": peak,
    }
    files = {
        "result": result,
        "records": {
            "variables": count,
            "gates": gates,
            "library": library(),
            "witness_rows": records,
        },
    }
    if certify:
        instance, meaning = linked_problem(count, gates)
        proof = exact_cover.solve(instance)
        exact_cover.verify(instance, proof)
        if proof["count"] != ways:
            raise ArithmeticError("inconsistent record count")
        files.update(instance=instance, rows=meaning, proof=proof)
    if export:
        export.mkdir(parents=True)
        for name, data in files.items():
            (export / f"{name}.json").write_text(
                json.dumps(data) + "\n", encoding="ascii"
            )
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("problem", type=Path)
    p.add_argument("--export", type=Path, help="write records to a fresh folder")
    p.add_argument(
        "--certify",
        action="store_true",
        help="also compile ordinary cover and verify its count certificate",
    )
    args = p.parse_args()
    try:
        data = exact_cover.read_cli_problem(args.problem)
        print(json.dumps(solve(data, args.export, args.certify), indent=2))
    except (ValueError, OSError) as e:
        p.error(str(e))


if __name__ == "__main__":
    main()
