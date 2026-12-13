"""Version-specific RDKit ring perception on five action graphs and a tiny control.

Cycle vectors use one bit per undirected bond. A union covering every bond
can still fail to span the binary cycle space. Compare GetSSSR and
GetSymmSSSR on separate molecules with cleared ring caches. Counts of
[R1] and [R2] atoms refer to the symmetrized ring lists. The graph-only
control is the eight-vertex Möbius ladder, without any stereochemical claim.
"""

import argparse
import json
import sys
from collections import Counter, deque
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from regular_stereo_labels import prepare
from ring_span import complete
from stereo_action_ring import layout

# SSSR length/rank, symmetrized length/rank, SMARTS [R1] and [R2] counts.
# Other builds get an observational report with no pinned ring counts.
EXPECTED = {
    "2025.09.6": {
        "W8": (4, 4, 4, 4, 0, 8),
        "V4": (4, 4, 4, 4, 48, 8),
        "S3": (5, 5, 5, 5, 72, 12),
        "A4": (8, 8, 8, 8, 144, 24),
        "C4xC4": (16, 16, 20, 16, 0, 112),
        "A5": (40, 40, 40, 40, 720, 120),
    },
    "2026.09.3": {
        "W8": (5, 5, 12, 5, 0, 0),
        "V4": (5, 5, 6, 5, 0, 48),
        "S3": (7, 7, 8, 7, 0, 72),
        "A4": (13, 13, 14, 13, 0, 144),
        "C4xC4": (17, 17, 24, 17, 0, 0),
        "A5": (61, 61, 100, 61, 0, 0),
    },
}


def _graphs():
    yield "W8", 16, Chem.MolFromSmiles("C12C3C4C1C1C3C2C41")
    for name, order, a, b in [
        ("V4", 4, (1, 0, 3, 2), (2, 3, 0, 1)),
        ("S3", 6, (1, 2, 0), (0, 2, 1)),
        ("A4", 12, (1, 2, 0, 3), (0, 2, 3, 1)),
        ("C4xC4", 16, (1, 2, 3, 0, 4, 5, 6, 7), (0, 1, 2, 3, 5, 6, 7, 4)),
        ("A5", 60, (1, 2, 0, 3, 4), (0, 1, 3, 4, 2)),
    ]:
        z = prepare(len(a), [a, b])
        assert len(z.group) == order
        yield name, order, layout(z).molecule(z.words[0])


def _vector(m, ring):
    path = list(ring)
    assert len(set(path)) == len(path) >= 3
    mask = 0
    for u, v in zip(path, path[1:] + path[:1], strict=True):
        bond = m.GetBondBetweenAtoms(u, v)
        assert bond is not None
        mask |= 1 << bond.GetIdx()
    assert mask.bit_count() == len(path)
    return mask


def _rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            bit = v & -v
            if bit not in pivots:
                pivots[bit] = v
                break
            v ^= pivots[bit]
    return len(pivots)


def _audit(m, method, dest=None):
    fresh = Chem.Mol(m)
    fresh.ClearComputedProps(includeRings=True)
    rings = [tuple(r) for r in method(fresh)]
    vectors = [_vector(fresh, ring) for ring in rings]
    covered = 0
    for v in vectors:
        covered |= v
    assert covered.bit_count() == m.GetNumBonds()
    rank = _rank(vectors)
    edges = [(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in fresh.GetBonds()]
    result = complete(m.GetNumAtoms(), edges, iter(rings))
    dimension = m.GetNumBonds() - m.GetNumAtoms() + 1
    assert result["cycle_rank"] == dimension and result["input_rank"] == rank
    extra = [_vector(fresh, ring) for ring in result["additions"]]
    assert len(extra) == dimension - rank
    assert _rank(vectors + extra) == dimension
    if dest:
        dest.mkdir(parents=True, exist_ok=True)
        data = {"n": m.GetNumAtoms(), "edges": edges, "rings": rings}
        for suffix, record in (("input", data), ("output", result)):
            (dest / f"{method.__name__}-{suffix}.json").write_text(
                json.dumps(record) + "\n", encoding="ascii"
            )
    return fresh, (len(vectors), rank), tuple(sorted(map(len, result["additions"])))


def _shortest(adj, start, end):
    """Find the shortest cycle through one edge by bypassing that edge."""
    queue = deque([(start, 0)])
    seen = {start}
    while queue:
        u, d = queue.popleft()
        for v in adj[u]:
            if v == end:
                if u != start:
                    return d + 2
            elif v not in seen:
                seen.add(v)
                queue.append((v, d + 1))
    raise AssertionError("bridge in action graph")


def _measure(m, order, dest=None):
    assert len(Chem.GetMolFrags(m)) == 1
    maps = m.GetSubstructMatches(
        m, uniquify=False, useChirality=False, maxMatches=order + 1
    )
    assert len(maps) == order
    _, sssr, added = _audit(m, Chem.GetSSSR, dest)
    symm, symm_stats, more = _audit(m, Chem.GetSymmSSSR, dest)
    info = symm.GetRingInfo()
    adj = [tuple(n.GetIdx() for n in a.GetNeighbors()) for a in symm.GetAtoms()]
    minima = Counter()
    for b in symm.GetBonds():
        size = _shortest(adj, b.GetBeginAtomIdx(), b.GetEndAtomIdx())
        assert info.MinBondRingSize(b.GetIdx()) == size
        minima[size] += 1
    queries = tuple(
        len(
            symm.GetSubstructMatches(
                Chem.MolFromSmarts(f"[R{i}]"), maxMatches=m.GetNumAtoms()
            )
        )
        for i in (1, 2)
    )
    return sssr + symm_stats + queries, dict(sorted(minima.items())), added, more


def main() -> None:
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    pinned = EXPECTED.get(rdBase.rdkitVersion)
    print("RDKit", rdBase.rdkitVersion, "pinned" if pinned else "unprofiled")
    for name, order, m in _graphs():
        n, e = m.GetNumAtoms(), m.GetNumBonds()
        stats, minima, added, more = _measure(
            m, order, args.export / name if args.export else None
        )
        if pinned:
            assert stats == pinned[name], (name, stats)
            assert added == more
        for seed in (0, 1):
            ids = list(range(n))
            Random(seed).shuffle(ids)
            shuffled = Chem.RenumberAtoms(m, ids)
            assert _measure(shuffled, order) == (stats, minima, added, more)
        a, b, c, d, r1, r2 = stats
        rank = e - n + 1
        print(
            f"{name} atoms {n} covered bonds {e}/{e} maps {order} cycle rank {rank}"
            f" SSSR {a}/{b} Symm {c}/{d} (length/rank) additions {rank - b}/{rank - d}"
            f" R1/R2 {r1}/{r2} minimum bond cycle sizes {minima} extra lengths {dict(Counter(added))}"
        )
    print("Two atom renumberings per graph. All completed families have full rank.")


if __name__ == "__main__":
    main()
