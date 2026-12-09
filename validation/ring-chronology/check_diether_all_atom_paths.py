"""Lift the deposited diether paths to all atoms and certify straight-line motions."""

import argparse
from collections import Counter
import gzip
from itertools import combinations

import numpy as np
from rdkit import Chem

from check_diether_end_exchange import (
    HUBS,
    PACKET,
    QUATERNIONS,
    certificate,
    good_center,
    rotation,
)
from check_diether_stereo_orbits import constitutional, edges
from alkene_link_mirror_path import separate_incident, separate_nonincident

DATA = PACKET.parent.parent / "diether-straight-paths"
COMP = str.maketrans("RS", "SR")


def order(m, heavy):
    def hydrogens(i):
        return sorted(
            a.GetIdx()
            for a in m.GetAtomWithIdx(heavy[i]).GetNeighbors()
            if a.GetAtomicNum() == 1
        )

    ids = list(heavy)
    for h in HUBS:
        (a,) = hydrogens(h)
        ids.append(a)
    parents = []
    for i in range(72):
        if i in HUBS:
            continue
        pair = hydrogens(i)
        assert len(pair) in (0, 2)
        ids.extend(pair)
        parents.extend([i] * len(pair))
    assert sorted(ids) == list(range(208))
    return ids, parents


def raw(m, order):
    return np.rint(m.GetConformer().GetPositions()[order] * 1_000_000).astype(np.int64)


def rotated(a, q):
    den, mat = rotation(q)
    # Python integer dot products, then an explicit range check at int64 conversion.
    return np.asarray(
        a.astype(object) @ np.array(mat, dtype=object), dtype=np.int64
    ), den


def build(records, tag, case):
    reflecting = tag in ("positive", "unlink-mirror")
    swap = tag != "unlink-mirror"
    dest = case.translate(COMP) if reflecting else case
    dest = dest[::-1] if swap else dest
    family = tag.split("-")[0]
    src, target = records[family, case], records[family, dest]
    g, t = map(constitutional, (src, target))
    (perm,) = (
        p
        for p in t.GetSubstructMatches(g, uniquify=False)
        if tuple(p[h] for h in HUBS) == (HUBS[::-1] if swap else HUBS)
    )
    I, parents = order(src, range(72))
    P, p2 = order(target, perm)
    assert parents == p2
    E = sorted(tuple(sorted((I.index(i), I.index(j)))) for i, j in edges(src))
    assert E == sorted(
        tuple(sorted((P.index(i), P.index(j)))) for i, j in edges(target)
    )
    assert len(E) == 210
    J = [
        [h] + [I.index(a.GetIdx()) for a in src.GetAtomWithIdx(h).GetNeighbors()]
        for h in HUBS
    ]
    a, y = raw(src, I), raw(target, P)
    if reflecting:
        y[:, 0] *= -1
    if tag.startswith("unlink"):
        if reflecting:
            from check_diether_unlink_mirrors import QUATERNIONS as MIRROR_QUATERNIONS

            q = MIRROR_QUATERNIONS[case]
        else:
            q = QUATERNIONS[case]
        y, den = rotated(y, q)
        a = np.asarray(a.astype(object) * den, dtype=np.int64)
        middle = [a[:76], y[:76]]
    else:
        den = 1
        with np.load(DATA / tag / (case + ".npz"), allow_pickle=False) as f:
            middle = f["path"]
        assert (
            middle.dtype == np.int64
            and middle.shape[1:] == (76, 3)
            and len(middle) >= 2
        )
        assert np.array_equal(middle[0], a[:76]) and np.array_equal(middle[-1], y[:76])
    # Arbitrarily short opposite C–H rays, constant in the laboratory frame.
    # Every success is decided below by exact checks on the resulting bonds.
    direction = np.array([31, 47, 71], dtype=np.int64) * (40 * den)
    offsets = np.tile([direction, -direction], (len(parents) // 2, 1))

    def shorten(v):
        out = v.copy()
        starts = v[parents].astype(object)
        out[76:] = np.asarray(
            starts + (v[76:].astype(object) - starts) // 64, dtype=np.int64
        )
        return out

    result = [a, shorten(a)]
    for v in middle:
        assert np.max(np.abs(v.astype(object))) + int(max(abs(direction))) < 2**63
        result.append(np.concatenate((v, v[parents] + offsets)))
    result.extend((shorten(y), y))
    return result, E, J


class Verifier:
    def __init__(self, edges):
        dis, inc = [], []
        for e, f in combinations(edges, 2):
            overlap = set(e) & set(f)
            if overlap:
                (h,) = overlap
                inc.append(
                    (h, next(i for i in e if i != h), next(i for i in f if i != h))
                )
            else:
                dis.append((*e, *f))
        self.dis = np.asarray(dis)
        self.inc = inc
        assert len(dis) + len(inc) == 21945

    def bounds(self, frame):
        a, b, c, d = frame[self.dis.T]
        # Four endpoint inequalities, in one fixed coordinate direction.
        return (
            np.maximum(a, b) < np.minimum(c, d),
            np.minimum(a, b) > np.maximum(c, d),
        )

    def replay(self, frames, stars):
        count = Counter()
        p = self.bounds(frames[0])
        for a, b in zip(frames, frames[1:]):
            q = self.bounds(b)
            mask = np.any((p[0] & q[0]) | (p[1] & q[1]), axis=1)
            count["axis"] += int(np.count_nonzero(mask))
            p = q
            A, B = a.tolist(), b.tolist()
            for ix, test in (
                (self.dis[~mask].tolist(), separate_nonincident),
                (self.inc, separate_incident),
                (stars, good_center),
            ):
                for ids in ix:
                    try:
                        count["terminal"] += certificate(
                            [A[i] for i in ids], [B[i] for i in ids], test
                        )
                    except ValueError as exc:
                        raise ValueError(
                            f"segment {count['segments']} and atoms {ids} failed certification"
                        ) from exc
            count["segments"] += 1
        return count


def jobs(records):
    for tag in ("negative", "positive", "unlink-swap", "unlink-mirror"):
        for fam, s in sorted(records):
            if fam != tag.split("-")[0]:
                continue
            if tag == "positive":
                include = s <= s.translate(COMP)[::-1]
            elif tag == "unlink-mirror":
                include = s < s.translate(COMP)
            else:
                include = s < s[::-1]
            if include:
                yield tag, s


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--family", choices=("negative", "positive", "unlink-swap", "unlink-mirror")
    )
    p.add_argument("--word")
    args = p.parse_args()
    with gzip.open(PACKET, "rb") as f:
        records = {
            (m.GetProp("ParentState"), m.GetProp("OrderedCIP")): m
            for m in Chem.ForwardSDMolSupplier(f, removeHs=False)
        }
    assert len(records) == 48
    all_jobs = list(jobs(records))
    assert Counter(t for t, _ in all_jobs) == {
        "negative": 6,
        "positive": 10,
        "unlink-swap": 6,
        "unlink-mirror": 8,
    }
    selected = [
        (t, s)
        for t, s in all_jobs
        if (not args.family or t == args.family) and (not args.word or s == args.word)
    ]
    if not selected:
        p.error("no matching path")
    total = Counter()
    for t, s in selected:
        path, E, J = build(records, t, s)
        st = Verifier(E).replay(path, J)
        total.update(st)
        print(t, s, st["segments"], "continuous intervals verified", flush=True)
    print(
        f"{len(selected)} paths, {total['segments']} intervals, {21945 * total['segments']:,} bond-pair interval checks, {4 * total['segments']:,} tetrahedral interval checks."
    )


if __name__ == "__main__":
    main()
