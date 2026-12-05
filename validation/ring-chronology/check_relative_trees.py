"""Cross-check nested ring donor specifications against the frozen Jmol and RDKit readers."""
import argparse
import json
import random
from collections import Counter
from pathlib import Path

from rdkit import Chem, __version__
from check_alkene_auxiliaries import pairing
from check_bond_orientation import neighbors, prepared, read, samples
from check_donor_geometry import CCW, CW, volume
from check_donor_retention import candidate, fixed_face
from check_relative_ordered import allowed, partitions


def geometry(case):
    mol = prepared(case, False)
    ns = neighbors(mol)
    (p, q, _), = [b for b in case["bonds"] if b[2] == 2]
    axis = (p, q, *(i for i in ns[p] if i != q), *(i for i in ns[q] if i != p))
    cis = pairing(case["points"], *axis)
    fixed_face(mol, axis, cis)
    sites = []
    signs = 0
    for atom, rays in enumerate(ns):
        if candidate(case, atom, rays):
            det = volume(case["points"], rays)
            if det == 0:
                raise ValueError("flat tetrahedron in panel")
            if det < 0:
                signs |= 1 << len(sites)
            sites.append(dict(atom=atom, rays=rays))
    return mol, p, q, cis, sites, signs


def direct(mol, p, q, sites, mask):
    mol = Chem.Mol(mol)
    for i, s in enumerate(sites):
        mol.GetAtomWithIdx(s["atom"]).SetChiralTag(CW if mask & (1 << i) else CCW)
    return read(mol, p, q)[0]


def groupings(n):
    yield (0,) * n
    yield (1,) * n
    yield tuple(range(1, n + 1))
    for i in range(n):
        yield tuple(int(i == j) for j in range(n))
    if n <= 4:
        yield from partitions(n)
    else:
        rng = random.Random(20261203 + n)
        for _ in range(56):
            yield tuple(rng.randrange(4) for _ in range(n))


def export(path):
    grouped = {}
    for family, seed, case in samples():
        if family in {"endo", "population", "dependent"}:
            grouped.setdefault(family, []).append((seed, case))
    with path.open("w") as stream:
        for family, rows in grouped.items():
            _, first = rows[0]
            mol, p, q, cis, sites, _ = geometry(first)
            n = len(sites)
            masks = range(1 << n)
            jmol = {}
            for seed, case in rows:
                _, a, b, face, other, signs = geometry(case)
                if (a, b, face, other, first["bonds"]) != (p, q, cis, sites, case["bonds"]):
                    raise ValueError("coordinate series changed graph, planar pairing or physical donor order")
                for mask, label in zip((signs, signs ^ (len(masks)-1)), case["jmol"], strict=True):
                    if jmol.setdefault(mask, label) != label:
                        raise ValueError(f"inconsistent saved geometry at {family} {seed}")
            rdkit = [direct(mol, p, q, sites, mask) for mask in masks]
            disagreements = sum(rdkit[m] != lab for m, lab in jmol.items())
            if family == "endo":
                if disagreements == 0 or len(jmol) != len(masks):
                    raise ValueError("lost directional root control")
                reference = [jmol[k] for k in masks]
            else:
                if disagreements:
                    raise ValueError(f"matched hands disagree in {family}")
                reference = rdkit
            requests = [dict(mask=m, groups=[0]*n, allowed=[reference[m]]) for m in masks]
            # Anchor different partial observations on different known configurations.
            for i, groups in enumerate(dict.fromkeys(groupings(n))):
                mask = (i * 17 + 3) % len(masks)
                table = [reference[mask ^ k] for k in masks]
                requests.append(dict(mask=mask, groups=groups, allowed=allowed(table, groups)))
            if family == "dependent":
                bit = {s["atom"]: 1 << i for i, s in enumerate(sites)}
                for mask in masks:
                    def opposed(a, b):
                        return bool(mask & bit[a]) != bool(mask & bit[b])
                    sensitive = opposed(9, 13) and opposed(17, 21)
                    for hub in (7, 8):
                        if (reference[mask] != reference[mask ^ bit[hub]]) != sensitive:
                            raise ValueError(f"hub sensitivity differs at mask {mask}, atom {hub}")
                print("Dependent graph: either hub changes the outcome exactly when both child pairs "
                      "have opposite hands in the written neighbor orders (128 assignments).")
                hubs = tuple(1 if s["atom"] in (7, 8) else 0 for s in sites)
                for mask, expected in [(40, ["-"]), (42, ["E", "Z"])]:
                    outcomes = allowed([reference[mask ^ k] for k in masks], hubs)
                    if outcomes != expected:
                        raise ValueError("dependent hub square differs from its archived configurations")
                    requests.append(dict(mask=mask, groups=hubs, allowed=outcomes))
            record = dict(family=family, atoms=first["atoms"], bonds=first["bonds"], p=p, q=q,
                          cis=cis, sites=sites, requests=requests)
            print(json.dumps(record, separators=(",", ":")), file=stream)
            print(f"{family}: {len(rows)} tables, {len(jmol)} archived sign vectors, "
                  f"{disagreements} directional RDKit differences, {len(requests)} requests, "
                  f"full assignments {dict(sorted(Counter(reference).items()))}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    if __version__ != "2025.09.6":
        raise ValueError("requires RDKit 2025.09.6")
    old = Chem.GetUseLegacyStereoPerception()
    try:
        Chem.SetUseLegacyStereoPerception(False)
        export(args.output)
    finally:
        Chem.SetUseLegacyStereoPerception(old)
