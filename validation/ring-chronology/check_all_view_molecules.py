"""All viewing directions of five model glucans and nine crystal-derived rings.

The crystal host uses the major sites of beta-cyclodextrin. Enumerate in
fractional coordinates: an invertible cell matrix takes all nonzero depth
covectors bijectively to all nonzero covectors. No Euclidean distances are
evaluated in the fractional chart. For the five glucans, verify every forced
one-site change using explicit hydrogens, exact distance comparisons and
a separate RDKit coordinate readback.
"""

import argparse
import json
import sys
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from check_crystal_ring_torsions import CIF_HASH, SUCROSE, ring_labels
from glucopyranose_tree_cip import descriptors
from stereo_all_views import Framework, analyse, bits, dot, minimal, panel, regions, sub

DATA = ROOT / "docs/papers/data/glucan-ring-motion"
HASHES = {
    "reference-7": "8e0f6eaa1c5089e429e54a931170f2379bff503eebfcc4fd516c29ab0f3650a0",
    "linear-12": "313bea40c0af9149d99ddb4eeb546750b637a3af92caa7ea518193b28f348dfc",
    "linear-12-b": "4a854e0ab8f2ab3276340e252151a65b78aeb6b59ee6ad027983ad5ee792dc14",
    "branched-12": "5b53c41816724c9fe9078bf2c61441aa1990fbe5d7308c51d4edf0e881561d89",
    "branched-12-b": "2480cfaca4a9a371434c0f24d529ff7e9d4ea58e08692cc6cd0dc9a45ab88a3b",
}


def grid(a, scale):
    q = Fraction(a) * scale
    assert q.denominator == 1
    return int(q)


def ring(xyz):
    return {"xyz": xyz, "edges": [[i, (i + 1) % len(xyz)] for i in range(len(xyz))]}


def crystal_records(path):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == CIF_HASH
    rows = [line.split() for line in raw.decode().splitlines()]
    sites = {r[1]: r for r in rows if len(r) == 12 and r[0] in ("C", "O")}
    bonds = [
        (r[0], r[1])
        for r in rows
        if len(r) == 5
        and r[2] == "."
        and r[4] == "?"
        and r[0] in sites
        and r[1] in sites
        and "'" not in r[0] + r[1]
    ]
    names = ["C1"]
    for s in names:
        for a, b in bonds:
            if s in (a, b):
                t = b if s == a else a
                if t not in names:
                    names.append(t)
    assert len(names) == 77 and sum(sites[x][0] == "C" for x in names) == 42
    assert {k: sites[k][9] for k in names if sites[k][9] != "1"} == {
        "C6": "0.917(5)",
        "O5": "0.917(5)",
    }
    return names, sites, bonds


def host_labels(path):
    return crystal_records(path)[0]


def crystal(path):
    names, sites, bonds = crystal_records(path)
    xyz = [[grid(q.split("(")[0], 10**7) for q in sites[x][2:5]] for x in names]
    edges = [
        [names.index(a), names.index(b)] for a, b in bonds if a in names and b in names
    ]
    for j in range(7):
        ids = [names.index(i) for i in ring_labels(j)]
        assert all(
            [i, j] in edges or [j, i] in edges
            for i, j in zip(ids, ids[1:] + ids[:1], strict=True)
        )
        yield f"cyclodextrin-ring-{j + 1}", ring([xyz[i] for i in ids])
    yield "cyclodextrin-host", {"xyz": xyz, "edges": edges}


def glucan(name):
    path = DATA / (name + ".sdf")
    assert sha256(path.read_bytes()).hexdigest() == HASHES[name]
    lines = path.read_text().splitlines()
    n, m = int(lines[3][:3]), int(lines[3][3:6])
    atoms = lines[4 : 4 + n]
    xyz = [[grid(r[k : k + 10].strip(), 10000) for k in (0, 10, 20)] for r in atoms]
    edges = [[int(r[:3]) - 1, int(r[3:6]) - 1] for r in lines[4 + n : 4 + n + m]]
    meta = json.loads((DATA / (name.removesuffix("-b") + ".json")).read_text())
    roles = meta["residue_and_monomer_atom"]
    links = meta["links"]
    count = len(roles)
    assert all((r[31:34].strip() == "H") == (i >= count) for i, r in enumerate(atoms))
    label = {
        i: (res + 1, 6 - loc) for i, (res, loc) in enumerate(roles) if 1 <= loc <= 5
    }
    assert len(label) == 5 * (len(links) + 1)
    full = {"xyz": xyz, "edges": edges, "sites": list(label)}
    heavy = {
        "xyz": xyz[:count],
        "edges": [e for e in edges if max(e) < count],
        "sites": list(label),
    }
    free = set(label.values())
    for donor, (acceptor, slot) in enumerate(links, 2):
        free.remove((donor, 1))
        free.remove((acceptor + 1, min(slot, 5)))
    return path, full, heavy, links, label, free


def long_pairs(fw, heavy):
    """Exact minima for pairs separated by four or more graph edges."""
    pairs = []
    for i, p in enumerate(fw.xyz):
        ball = {i}
        for _ in range(3):
            ball.update([v for u in ball for v, _ in fw.adj[u]])
        for j in range(i):
            if j not in ball:
                v = sub(p, fw.xyz[j])
                pairs.append((i, j, dot(v, v), i < heavy))
    return pairs


def cip(mol, xyz):
    from rdkit import Chem
    from rdkit.Chem import rdCIPLabeler

    copy = Chem.Mol(mol)
    Chem.RemoveStereochemistry(copy)
    for i, p in enumerate(xyz):
        copy.GetConformer().SetAtomPosition(i, p)
    params = Chem.MolWriterParams()
    params.includeStereo = False
    params.forceV3000 = True
    params.precision = 10
    block = Chem.MolToMolBlock(copy, params)
    read = Chem.MolFromMolBlock(block, removeHs=False)
    assert read is not None and read.GetNumAtoms() == len(xyz)
    Chem.RemoveStereochemistry(read)
    Chem.AssignStereochemistryFrom3D(read)
    rdCIPLabeler.AssignCIPLabels(read)
    return block, {
        a.GetIdx(): a.GetProp("_CIPCode")
        for a in read.GetAtoms()
        if a.HasProp("_CIPCode")
    }


def screened_panel(fw, pairs, limit, all_limit, seed):
    """Only pairs still equal on all forced sites can require a new reading.

    A direction arc cannot be screened at one representative. Reject
    this finite replay unless *every* outstanding collision is isolated.
    """
    todo = {}
    intersections = 0
    passed = 0

    def accepted(axis, flip):
        src = [dot(p, axis) for p in fw.xyz]
        d = fw.lift(axis, flip)
        den = dot(axis, axis)
        for i, j, d2, heavy in pairs:
            # New squared length minus old = difference of squared depths.
            if (d2 - (limit if heavy else all_limit)) * den + (d[i] - d[j]) ** 2 < (
                src[i] - src[j]
            ) ** 2:
                return False
        return True

    for reg in regions(fw):
        pairs_of_rows = [
            (a, b)
            for a, b in combinations(reg.signs, 2)
            if not ((a ^ b) & seed) and (a ^ b) & fw.site_mask
        ]
        if not pairs_of_rows:
            continue
        assert reg.kind in ("intersection", "closure_point"), "continuous screen needed"
        intersections += 1
        success = {0: True}
        for a, b in pairs_of_rows:
            for t in [a, b]:
                if t not in success:
                    success[t] = accepted(reg.axis, t)
            if success[a] and success[b]:
                passed += 1
                diff = (a ^ b) & fw.site_mask
                todo.setdefault(diff, (reg.axis, a, b))
    extra = panel(todo)
    return {
        "forced_by_singletons": list(bits(seed)),
        "chosen": list(bits(seed | extra)),
        "isolated_axes_checked": intersections,
        "surviving_pairs": passed,
        "extra_constraints": [
            {
                "sites": list(bits(m)),
                "axis": list(todo[m][0]),
                "flips": [list(bits(x)) for x in todo[m][1:]],
            }
            for m in minimal(todo)
        ],
    }


def read_flips(path, full, heavy, checks, links, labels, folder):
    from rdkit import Chem

    mol = Chem.MolFromMolFile(str(path), removeHs=False)
    assert mol is not None
    fw = Framework(full)
    pairs = long_pairs(fw, len(heavy["xyz"]))
    limit = min(d for _, _, d, h in pairs if h)
    all_limit = min(d for _, _, d, _ in pairs)

    def expected(flips):
        words = descriptors(links, flips)
        return {i: words[r - 1][s - 1] for i, (r, s) in labels.items()}

    blocks = []
    old, ref = cip(mol, [[x / 10000 for x in p] for p in fw.xyz])
    assert ref == expected([])
    blocks.append(old + ">  <CHANGE>\noriginal\n\n$$$$\n")
    heavy_ok = []
    all_ok = []
    closest = []
    seed = 0
    for row in checks["minimal_differences"]:
        (i,) = row["sites"]
        axis = row["axis"]
        mask = next(
            sum(1 << j for j in flipped) for flipped in row["flips"] if i in flipped
        )
        assert set(bits(mask & fw.site_mask)) == {i}
        d = fw.lift(axis, mask)
        src = [dot(p, axis) for p in fw.xyz]
        change = [new - prior + src[0] for prior, new in zip(src, d, strict=True)]
        denom = dot(axis, axis)
        xyz = [
            [
                (u * denom + v * k) / (denom * 10000)
                for u, v in zip(p, axis, strict=True)
            ]
            for p, k in zip(fw.xyz, change, strict=True)
        ]
        r, s = labels[i]
        block, letters = cip(mol, xyz)
        tag = f"{r}:C{s}"
        assert letters == expected([(r - 1, s)])
        assert [j for j in ref if ref[j] != letters[j]] == [i]
        blocks.append(block + f">  <CHANGE>\n{tag}\n\n$$$$\n")
        best = best_heavy = None
        for a, b, d2, h in pairs:
            k = change[a] - change[b]
            v = d2 * denom + k * (2 * (src[a] - src[b]) + k)
            if best is None or v < best:
                best = v
            if h and (best_heavy is None or v < best_heavy):
                best_heavy = v
        assert best > 0
        if best_heavy >= limit * denom:
            heavy_ok.append(tag)
        if best >= all_limit * denom:
            all_ok.append(tag)
        if tag in heavy_ok and tag in all_ok:
            seed |= 1 << i
        closest.append(
            [tag, str(Fraction(best_heavy, denom)), str(Fraction(best, denom))]
        )
    if folder:
        (folder / (path.stem + "-variants.sdf")).write_text("".join(blocks))
    return {
        "screened": screened_panel(fw, pairs, limit, all_limit, seed),
        "coordinate_records": len(blocks),
        "start_min_squared_ticks": [limit, all_limit],
        "retained_heavy": heavy_ok,
        "retained_all": all_ok,
        "min_squared_ticks": closest,
    }


def replay(cif, folder):
    def survey(tag, case):
        result = analyse(Framework(case))
        if folder:
            for desc, content in (("input", case), ("report", result)):
                (folder / f"{tag}-{desc}.json").write_text(
                    json.dumps(content, indent=2) + "\n"
                )
        return result

    answers = {}
    cases = {
        name: ring([[grid(str(z), 10000) for z in p] for p in pts])
        for name, (_, pts) in SUCROSE.items()
    }
    cases.update(crystal(cif))
    for name, case in cases.items():
        ans = survey(name, case)
        if name == "cyclodextrin-host":
            assert len(ans["sites"]) == 35 and len(ans["uniform_panel"]) == 21
            assert ans["worst_per_view_minimum"] == 2
        else:
            assert max(rec["lifts"] for rec in ans["strata"]) == 2
        answers[name] = ans
    for name in HASHES:
        path, full, heavy, links, labels, free = glucan(name)
        info = {}
        for key, case in [("heavy", heavy), ("full", full)]:
            ans = survey(name + "-" + key, case)
            assert {labels[i] for i in ans["uniform_panel"]} == free
            assert len(free) == 3 * (1 + len(links)) + 2
            assert ans["worst_per_view_minimum"] == 3
            assert all(len(r["sites"]) == 1 for r in ans["minimal_differences"])
            info[key] = {k: v for k, v in ans.items() if k != "minimal_differences"}
        info["necessary"] = [f"{r}:C{s}" for r, s in sorted(free)]
        info["readback"] = read_flips(path, full, heavy, ans, links, labels, folder)
        answers[name] = info
    return answers


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cif", type=Path)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
    print(json.dumps(replay(args.cif, args.export), indent=2))
