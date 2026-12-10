"""Name-blind repeated-subtree predictions and public name round trips."""

import argparse
import hashlib
import json
import subprocess
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

from check_glucan_external_records import (
    atomic,
    local,
    neigh,
    rooted_sites,
    sugar_rings,
)
from check_glucan_prefix_scope import OPSIN
from check_glucopyranose_tree_cip import MONOMER, network_descriptors, network_molecule
from rdkit import Chem

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/glycan-fragment-transfer"
BASE = Chem.MolFromSmiles(MONOMER)
(ROW,) = sugar_rings(BASE)
HANDS = tuple(local(BASE, ROW, c) for c in range(1, 6))


class Outside(ValueError):
    """A structure is outside the stated chemical domain."""


def require(test, message):
    if not test:
        raise Outside(message)


def inventory(m, size=None):
    require(
        all(not a.GetIsotope() and not a.GetFormalCharge() for a in m.GetAtoms()),
        "isotope or charge",
    )
    try:
        rows = sugar_rings(m)
    except (AssertionError, ValueError):
        raise Outside("nonstandard sugar ring") from None
    require(rows and (size is None or len(rows) == size), "pyranose count")
    n = len(rows)
    lookup = {atom: (r, c) for r, row in enumerate(rows) for c, atom in enumerate(row)}
    edges = []
    incoming = {}
    children = [{} for _ in rows]
    nac = set()
    for r, row in enumerate(rows):
        (a,) = set(neigh(m, row[1])) - set(row[:6])
        require(atomic(m, a) == 8, "non-O donor")
        more = set(neigh(m, a)) - {row[1]}
        if more:
            require(
                len(more) == 1 and next(iter(more)) in lookup, "external attachment"
            )
            parent, slot = lookup[next(iter(more))]
            require(
                parent != r and slot in (2, 3, 4, 6) and slot not in children[parent],
                "nonstandard acceptor",
            )
            edges.append((r, parent, slot))
            incoming[r] = (parent, slot)
            children[parent][slot] = r
        (b,) = set(neigh(m, row[2])) - set(row[:6])
        if atomic(m, b) == 7:
            nac.add(r)
    require(size is None or len(nac) == 2, "acetamido count")
    roots = set(range(n)) - incoming.keys()
    require(len(roots) == 1, "reducing root count")
    (root,) = roots
    locs = {root: ()}

    def walk(i):
        for s, j in children[i].items():
            require(j not in locs, "residue cycle")
            locs[j] = (*locs[i], s)
            walk(j)

    walk(root)
    require(len(locs) == n, "disconnected residues")
    hands = [tuple(local(m, row, c) for c in range(1, 6)) for row in rows]
    unknown = {
        (i, c) for i, h in enumerate(hands) for c, p in enumerate(h, 1) if p is None
    }
    require(unknown <= {(root, 1)}, "unspecified nonreducing stereochemistry")
    flips = {
        (i, c)
        for i, h in enumerate(hands)
        for c, p in enumerate(h, 1)
        if p and p != HANDS[c - 1]
    }
    rebuilt, idx = network_molecule(n, edges, flips, nac)
    for i, c in unknown:
        rebuilt.GetAtomWithIdx(idx[i, 6 - c]).SetChiralTag(
            Chem.ChiralType.CHI_UNSPECIFIED
        )
    require(
        Chem.MolToSmiles(m) == Chem.MolToSmiles(rebuilt),
        "full graph differs from reconstructed model",
    )
    words = network_descriptors(n, edges, flips, nac)

    @cache
    def signature(i):
        return (
            hands[i],
            i in nac,
            tuple((s, signature(j)) for s, j in sorted(children[i].items())),
        )

    groups = defaultdict(list)
    for i, (p, s) in incoming.items():
        groups[signature(i)].append(i)
    conflicts = []
    predicted = []
    for group in groups.values():
        if len({words[i][0] for i in group}) < 2:
            continue
        conflicts.append(sorted(locs[i] for i in group))
        for i in group:
            p, s = incoming[i]
            if s in (2, 3, 4) and not (s == 3 and p in nac):
                predicted.append(locs[i])
    return {"groups": sorted(conflicts), "predicted": sorted(predicted)}


def predict(structures):
    result = {}
    for r in structures:
        try:
            result[r["CID"]] = inventory(Chem.MolFromSmiles(r["SMILES"]), 7)
        except Outside as e:
            result[r["CID"]] = {"outside": str(e)}
    return json.loads(json.dumps(result))


def frozen():
    records = json.loads((DATA / "structures.json").read_text())
    cids = json.loads((DATA / "formula-cids.json").read_text())["IdentifierList"]["CID"]
    assert len(cids) == len(records) == len(set(cids)) and set(cids) == {
        r["CID"] for r in records
    }
    results = predict(records)
    return records, results


def compare(records, results, jar=None):
    names = {
        str(r["CID"]): r.get("IUPACName", "")
        for r in json.loads((DATA / "names.json").read_text())
    }
    parsed = json.loads((DATA / "parsed.json").read_text())
    structural = {str(r["CID"]): r for r in records}
    cohort = [k for k, v in results.items() if "outside" not in v]
    assert set(parsed) == set(cohort) and names.keys() == structural.keys()
    if jar:
        assert hashlib.sha256(jar.read_bytes()).hexdigest() == OPSIN
        raw = subprocess.run(
            ["java", "-Xmx256m", "-jar", str(jar), "-osmi"],
            input="".join(names[k] + "\n" for k in cohort),
            text=True,
            capture_output=True,
            check=True,
        )
        assert raw.stdout.splitlines() == [parsed[k] for k in cohort]
    c = Counter()
    report = {}
    identical = defaultdict(list)
    for k in cohort:
        assert names[k] and parsed[k]
        r = structural[k]
        m = Chem.MolFromSmiles(r["SMILES"])
        u = Chem.MolFromSmiles(parsed[k])
        assert Chem.MolToInchiKey(m) == r["InChIKey"]
        assert Chem.MolToSmiles(m, isomericSmiles=False) == Chem.MolToSmiles(
            u, isomericSmiles=False
        )
        a, b = rooted_sites(m), rooted_sites(u)
        assert a.keys() == b.keys()
        assert {s for s in a if a[s][0] is None} == {s for s in b if b[s][0] is None}
        c["defined"] += sum(v[0] is not None for v in a.values())
        wrong = {s for s in a if a[s][0] != b[s][0]}
        assert wrong == {s for s in a if a[s][1] != b[s][1]}
        assert (not wrong) == (Chem.MolToSmiles(m) == Chem.MolToSmiles(u))
        pred = {(tuple(p), 1) for p in results[k]["predicted"]}
        mixed = set()
        for group in results[k]["groups"]:
            sites = {(tuple(p), 1) for p in group}
            mixed.update(sites)
            if sites & wrong:
                assert len({b[s][1] for s in sites}) == 1
                c["collapsed groups"] += 1
            else:
                c["intact mixed groups"] += 1
        assert wrong <= mixed
        c["positive"] += bool(pred)
        c["total"] += 1
        c["wrong records"] += bool(wrong)
        c["wrong sites"] += len(wrong)
        c["correct exact prediction"] += wrong == pred
        c["tp sites"] += len(pred & wrong)
        c["fp sites"] += len(pred - wrong)
        c["fn sites"] += len(wrong - pred)
        c["no mixed, clean"] += not mixed and not wrong
        report[k] = [
            {
                "path": site[0],
                "locant": site[1],
                "source": a[site][1],
                "parsed": b[site][1],
            }
            for site in sorted(wrong)
        ]
        identical[names[k]].append(k)
    collisions = []
    for name, group in identical.items():
        if len(group) == 1:
            continue
        i, j = sorted(group, key=int)
        sr = [Chem.MolFromSmiles(structural[k]["SMILES"]) for k in (i, j)]
        assert len({Chem.MolToSmiles(m, isomericSmiles=False) for m in sr}) == 1
        left, right = map(rooted_sites, sr)
        delta = [s for s in left if left[s][0] != right[s][0]]
        assert (
            len(delta) == 1
            and delta[0][1] == 1
            and left[delta[0]][0] == -right[delta[0]][0]
        )
        assert parsed[i] == parsed[j]
        collisions.append(
            {
                "cids": [int(i), int(j)],
                "path": delta[0][0],
                "inchikeys": [Chem.MolToInchiKey(m) for m in sr],
                "parsed_inchikey": Chem.MolToInchiKey(Chem.MolFromSmiles(parsed[i])),
                "name_length": len(name),
                "sha256": hashlib.sha256(name.encode()).hexdigest(),
            }
        )
    assert len(collisions) == 4
    assert (
        c["total"],
        c["wrong records"],
        c["wrong sites"],
        c["correct exact prediction"],
        c["intact mixed groups"],
        c["tp sites"],
        c["fp sites"],
        c["fn sites"],
    ) == (129, 60, 74, 118, 6, 69, 11, 5)
    return json.loads(
        json.dumps({"counts": dict(c), "records": report, "collisions": collisions})
    )


def main():
    records, results = frozen()
    parser = argparse.ArgumentParser()
    parser.add_argument("--freeze", type=Path)
    parser.add_argument("--write-outcomes", type=Path)
    parser.add_argument("--opsin-jar", type=Path)
    args = parser.parse_args()
    if args.freeze:
        with args.freeze.open("x") as f:
            f.write(json.dumps(results, indent=1) + "\n")
    else:
        assert results == json.loads((DATA / "predictions.json").read_text())
        outcomes = compare(records, results, args.opsin_jar)
        if args.write_outcomes:
            with args.write_outcomes.open("x") as f:
                f.write(json.dumps(outcomes, indent=1) + "\n")
        else:
            assert outcomes == json.loads((DATA / "outcomes.json").read_text())
        print(outcomes["counts"])
        for pair in outcomes["collisions"]:
            print(pair["cids"], pair["inchikeys"], pair["parsed_inchikey"])
    print(Counter(v.get("outside", "eligible") for v in results.values()))
    print(
        "Predicted positive records:",
        sum(bool(v.get("predicted")) for v in results.values()),
        "Predicted inversions:",
        sum(len(v.get("predicted", ())) for v in results.values()),
    )


if __name__ == "__main__":
    main()
