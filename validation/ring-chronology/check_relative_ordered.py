"""Enumerate the allowed donor-group inversions independently of the Lean branch solver."""
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

from rdkit import Chem, __version__
from check_alkene_auxiliaries import pairing
from check_bond_orientation import neighbors, prepared, read, samples
from check_donor_geometry import CCW, CW, volume
from check_donor_retention import candidate, fixed_face


FAMILIES = {"four", "mixed", "paired", "shared", "bluebook"}


def partitions(n):
    """All partitions of the donors together with one fixed reference (block zero)."""
    def grow(groups, biggest):
        if len(groups) == n:
            yield tuple(groups)
            return
        for block in range(biggest + 2):
            yield from grow([*groups, block], max(biggest, block))
    yield from grow([], 0)


def allowed(table, groups):
    free = sorted(set(groups) - {0})
    outcomes = set()
    for flags in itertools.product((False, True), repeat=len(free)):
        flips = {0: False, **dict(zip(free, flags, strict=True))}
        mask = sum(1 << i for i, block in enumerate(groups) if flips[block])
        outcomes.add(table[mask])
    return sorted(outcomes)


def make_record(family, seed, case, full):
    m = prepared(case, False)
    ns = neighbors(m)
    (p, q, _), = [b for b in case["bonds"] if b[2] == 2]
    axis = (p, q, *(i for i in ns[p] if i != q), *(i for i in ns[q] if i != p))
    cis = pairing(case["points"], *axis)
    fixed_face(m, axis, cis)
    sites = []
    for i, rays in enumerate(ns):
        if not candidate(case, i, rays):
            continue
        det = volume(case["points"], rays)
        if det == 0:
            raise ValueError("undefined donor in archived configuration")
        m.GetAtomWithIdx(i).SetChiralTag(CCW if det > 0 else CW)
        sites.append(dict(atom=i, rays=rays, clockwise=det < 0))
    n = len(sites)
    table = []
    for mask in range(1 << n):
        v = Chem.Mol(m)
        for i, site in enumerate(sites):
            if mask & (1 << i) and not v.GetAtomWithIdx(site["atom"]).InvertChirality():
                raise ValueError("failed to invert specified donor")
        table.append(read(v, p, q)[0])
    if [table[0], table[-1]] != case["jmol"]:
        raise ValueError(f"archived reference or its reflection differs for {family} {seed}")
    cases = partitions(n) if full else sorted({(0,)*n, (1,)*n, tuple(range(1,n+1)),
                                                tuple(i % 2 for i in range(n)), tuple(1+i % 2 for i in range(n))})
    return dict(family=family, seed=seed, atoms=case["atoms"], bonds=case["bonds"], p=p, q=q, cis=cis,
                sites=sites, requests=[dict(groups=g, allowed=allowed(table, g)) for g in cases])


def export(path):
    seen = set()
    sizes = Counter()
    with path.open("w") as stream:
        for family, seed, case in samples():
            if family not in FAMILIES:
                continue
            record = make_record(family, seed, case, family not in seen)
            seen.add(family)
            for req in record["requests"]:
                sizes[len(req["allowed"])] += 1
            print(json.dumps(record, separators=(",", ":")), file=stream)
    if seen != FAMILIES:
        raise ValueError("missing donor family")
    print("Requests by number of distinct outcomes (including a tie):", dict(sorted(sizes.items())))


if __name__ == "__main__":
    if __version__ != "2025.09.6":
        raise ValueError("requires RDKit 2025.09.6")
    previous = Chem.GetUseLegacyStereoPerception()
    try:
        Chem.SetUseLegacyStereoPerception(False)
        export(Path(sys.argv[1]))
    finally:
        Chem.SetUseLegacyStereoPerception(previous)
