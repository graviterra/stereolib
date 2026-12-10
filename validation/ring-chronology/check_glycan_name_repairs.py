"""Infer descriptor-token incidence by binary interventions and verify source-guided repairs."""

import argparse
import gzip
import hashlib
import json
import re
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

from check_glucan_external_records import rooted_sites
from check_glucan_prefix_scope import OPSIN
from check_glycan_fragment_transfer import DATA
from rdkit import Chem


def offsets(name):
    return [m.start(1) for m in re.finditer(r"\d+([RS])(?=[,)])", name)]


def swap(name, positions):
    s = list(name)
    for k in positions:
        assert s[k] in "RS"
        s[k] = "S" if s[k] == "R" else "R"
    return "".join(s)


def batch(names, jar):
    assert hashlib.sha256(jar.read_bytes()).hexdigest() == OPSIN
    run = subprocess.run(
        ["java", "-Xmx256m", "-jar", str(jar), "-osmi"],
        input="".join(n + "\n" for n in names),
        text=True,
        capture_output=True,
        check=True,
    )
    out = run.stdout.splitlines()
    assert len(out) == len(names) and all(out)
    return out


def parity(m):
    return {k: v[0] for k, v in rooted_sites(m).items()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--opsin-jar", type=Path)
    parser.add_argument("--write-repairs", type=Path)
    args = parser.parse_args()
    read = lambda name: json.loads((DATA / name).read_text())
    base = read("parsed.json")
    original = {str(a["CID"]): a["IUPACName"] for a in read("names.json")}
    src = {str(a["CID"]): a for a in read("structures.json")}
    probes = json.loads(gzip.decompress((DATA / "coded-probes.json.gz").read_bytes()))
    assert probes.keys() == base.keys()
    counter = Counter()
    newnames = {}
    changes = {}
    fullprobes = []
    for cid, ref in base.items():
        before = Chem.MolFromSmiles(ref)
        target = Chem.MolFromSmiles(src[cid]["SMILES"])
        a, b = parity(before), parity(target)
        assert a.keys() == b.keys()
        assert {k for k in a if a[k] is None} == {k for k in b if b[k] is None}
        name = original[cid]
        off = offsets(name)
        slots = {k: 0 for k in a}
        assert len(off).bit_length() == len(probes[cid])
        for bit, p in enumerate(probes[cid]):
            fullprobes.append(
                swap(name, [k for j, k in enumerate(off, 1) if j & (1 << bit)])
            )
            pm = Chem.MolFromSmiles(p)
            assert Chem.MolToSmiles(before, False) == Chem.MolToSmiles(pm, False)
            v = parity(pm)
            assert a.keys() == v.keys()
            for k, sign in v.items():
                assert (a[k] is None) == (sign is None)
                if sign != a[k]:
                    slots[k] |= 1 << bit
        assert {i for k, i in slots.items() if a[k] is not None} == set(
            range(1, len(off) + 1)
        )
        wishes = defaultdict(set)
        for k, i in slots.items():
            assert bool(i) == (a[k] is not None)
            if i:
                wishes[i].add(a[k] != b[k])
        assert all(len(v) == 1 for v in wishes.values()), (
            "shared token requires opposite edits"
        )
        edits = [off[i - 1] for i, v in wishes.items() if True in v]
        if edits:
            changes[cid] = sorted(edits)
            newnames[cid] = swap(name, edits)
        counter["probes"] += len(probes[cid])
        counter["sites"] += sum(bool(v) for v in slots.values())
        counter["flips"] += len(edits)
    if args.opsin_jar:
        assert batch(fullprobes, args.opsin_jar) == [s for k in base for s in probes[k]]
    if args.write_repairs:
        assert args.opsin_jar
        returned = batch(list(newnames.values()), args.opsin_jar)
        repair = {
            cid: {"offsets": changes[cid], "diagnostic_name": name, "parsed_smiles": s}
            for (cid, name), s in zip(newnames.items(), returned, strict=True)
        }
        with args.write_repairs.open("x") as f:
            f.write(json.dumps(repair, indent=1) + "\n")
    else:
        repair = read("repairs.json")
    assert repair.keys() == newnames.keys()
    for cid, r in repair.items():
        assert newnames[cid] == r["diagnostic_name"] and changes[cid] == r["offsets"]
        m, q = map(Chem.MolFromSmiles, [src[cid]["SMILES"], r["parsed_smiles"]])
        assert Chem.MolToSmiles(m) == Chem.MolToSmiles(q) and Chem.MolToInchi(
            m
        ) == Chem.MolToInchi(q)
    if args.opsin_jar:
        assert batch(list(newnames.values()), args.opsin_jar) == [
            repair[cid]["parsed_smiles"] for cid in newnames
        ]
    assert len(newnames) == 60
    print(
        len(newnames),
        "repaired names; verified full stereochemical structures.",
        dict(counter),
    )


if __name__ == "__main__":
    main()
