"""Independent RDKit reading of the six- and eighteen-ring witnesses and CIP plans."""

import argparse
import json
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import corridor_cip as cip
import diamond_molecules as dm
import flexible_eighteen as ring
import flexible_six
from diamond_logic import methyl_ring
from flexible_six import require

TAGS = (Chem.ChiralType.CHI_TETRAHEDRAL_CCW, Chem.ChiralType.CHI_TETRAHEDRAL_CW)


def molecule(adj, bits, coords=None):
    mol = Chem.RWMol()
    for _ in adj:
        mol.AddAtom(Chem.Atom(6))
    for i, row in enumerate(adj):
        for j in row:
            if i < j:
                mol.AddBond(i, j, Chem.BondType.SINGLE)
    if coords is not None:
        carbons, hydrogens, parents = coords
        conf = Chem.Conformer(len(carbons) + len(hydrogens))
        for p in parents:
            mol.AddBond(p, mol.AddAtom(Chem.Atom(1)), Chem.BondType.SINGLE)
        for i, xyz in enumerate(carbons + hydrogens):
            conf.SetAtomPosition(i, tuple(x / 100 for x in xyz))
        mol.AddConformer(conf)
    Chem.SanitizeMol(mol)
    if coords is not None:
        Chem.AssignAtomChiralTagsFromStructure(mol)
    for v, row in enumerate(adj):
        atom = mol.GetAtomWithIdx(v)
        if len(row) < 3:
            atom.SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
            continue
        actual = [a.GetIdx() for a in atom.GetNeighbors() if a.GetAtomicNum() == 6]
        tag = TAGS[int(bits[v]) ^ dm.parity(actual)]
        if coords is None:
            atom.SetChiralTag(tag)
        else:
            require(atom.GetChiralTag() == tag, "3D chart mismatch")
    return mol.GetMol()


def labels(mol):
    for a in mol.GetAtoms():
        a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    return {
        a.GetIdx(): a.GetProp("_CIPCode")
        for a in mol.GetAtoms()
        if a.HasProp("_CIPCode")
    }


def chart(graph, word):
    it = iter(word)
    return "".join(
        str(int(next(it)) ^ dm.parity(row)) if len(row) >= 3 else "-" for row in graph
    )


def compare(graph, word, mol):
    expected = cip.descriptors(graph, word)
    require(expected == labels(mol), f"CIP mismatch at {word}")
    return "".join(expected.values())


def export_set(name, items, folder):
    graph = methyl_ring(6, range(4)) if name == "six" else methyl_ring(18, ring.SITES)
    adj = list(map(sorted, graph))
    entries = {}
    canonical = set()
    stats = Counter()
    with (folder / f"{name}.sdf").open("x") as out:
        for word, record in sorted(items.items()):
            bits = chart(graph, word)
            mol = molecule(graph, bits, record)
            mol.SetProp("RING_CHART", word)
            if name == "shared":
                mol.SetProp(
                    "BACKBONE", "reflected" if word[0] + word[-1] == "00" else "direct"
                )
            text = dm.sdf(mol, adj, bits, f"{name}-{word}")
            out.write(text)
            read = Chem.MolFromMolBlock(text, removeHs=False)
            frame = dm.frame_smiles(read, adj, bits)
            canonical.add(Chem.MolToSmiles(Chem.MolFromSmiles(frame["smiles"])))
            stats["records"] += 1
            stats["junctions"] += frame["junctions"]
            stats["default_tags"] += frame["default_smiles_tags"]
            if name != "six":
                frame["CIP"] = compare(graph, word, read)
                order = frame["smiles_to_carbon"]
                smi = Chem.MolFromSmiles(frame["smiles"])
                smi_labels = {order[k]: v for k, v in labels(smi).items()}
                require(
                    smi_labels == cip.descriptors(graph, word), "SMILES CIP mismatch"
                )
                stats["cip"] += len(frame["CIP"])
            entries[word] = frame
    stats["distinct_canonical"] = len(canonical)
    if name != "six":
        require(len(canonical) == 256, "canonical collapse in C18")
    (folder / f"{name}.json").write_text(json.dumps(entries, indent=2) + "\n")
    return stats


def plan_checks(folder):
    graphs = {
        f"K{n}": [[u for u in range(n) if u != v] for v in range(n)] for n in (4, 5)
    }
    graphs["mixed"] = [[1, 2, 3], [0, 4, 5, 6], [0], [0], [1], [1], [1]]
    graphs["theta"] = [[1, 2, 3], [0, 2, 3], [0, 1], [0, 1]]
    report = {}
    for name, graph in graphs.items():
        (folder / f"{name}.json").write_text(json.dumps(graph) + "\n")
        graph = cip.extend(graph, 3)
        n = len(cip.priority(graph))
        unique = set()
        rows = []
        for t in product("01", repeat=n):
            word = "".join(t)
            mol = molecule(graph, chart(graph, word))
            result = compare(graph, word, mol)
            unique.add(result)
            rows.append([word, result, Chem.MolToSmiles(mol)])
        require(len(unique) == 2**n, "missing assigned descriptor tuple")
        if name == "theta":
            smi = {labels: text for _, labels, text in rows}
            require(
                smi["RS"] == smi["SR"] and len(set(smi.values())) == 3,
                "theta end exchange",
            )
        (folder / f"{name}-descriptors.json").write_text(
            json.dumps(rows, indent=2) + "\n"
        )
        report[name] = {
            "carbons": len(graph),
            "descriptors": n * len(rows),
            "words": len(rows),
        }
    return report


def methyl_checks():
    totals = Counter()
    for n in range(3, 13):
        for code in range(1, 1 << n):
            sites = [i for i in range(n) if (code >> i) & 1]
            graph = methyl_ring(n, sites)
            directions = cip.methyl_priority(n, sites)
            word = "".join(str((i + code) % 2) for i in sites)
            observed = labels(molecule(graph, chart(graph, word)))
            totals["rings"] += 1
            for i, bit in zip(sites, word, strict=True):
                tied = all(
                    (j in directions) == ((2 * i - j) % n in directions)
                    for j in range(n)
                )
                require(tied == (directions[i] == 0), "reversal test")
                if not tied:
                    label = "SR"[int(bit) ^ (directions[i] > 0)]
                    require(
                        observed.get(i) == label, f"first difference at {(n, sites, i)}"
                    )
                    totals["decided"] += 1
                else:
                    totals["tied"] += 1
    return totals


def name_checks(out, jar):
    locants, plans = cip.lowest_locants(ring.N, ring.SITES)
    ((start, step),) = plans
    (table, other) = (
        json.loads((out / f"{s}.json").read_text()) for s in ("individual", "shared")
    )
    rows = []
    for word, entry in table.items():
        require(other[word]["CIP"] == entry["CIP"], "changed configuration")
        parts = sorted(
            (1 + (i - start) * step % ring.N, label)
            for i, label in zip(ring.SITES, entry["CIP"], strict=True)
        )
        prefix = ",".join(str(i) + label for i, label in parts)
        name = (
            f"({prefix})-" + ",".join(map(str, locants)) + "-octamethylcyclooctadecane"
        )
        rows.append((word, name, entry["smiles"]))
    (out / "names.tsv").write_text(
        "chart\tname\tsmiles\n" + "".join("\t".join(row) + "\n" for row in rows)
    )
    require(len({row[1] for row in rows}) == 256, "repeated names")
    report = {
        "names": len(rows),
        "origin": start,
        "direction": step,
        "locants": locants,
    }
    if jar:
        import hashlib
        import subprocess

        digest = hashlib.sha256(jar.read_bytes()).hexdigest()
        require(
            digest
            == "300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45",
            "use OPSIN CLI 2.10.0 jar with dependencies",
        )
        parsed = subprocess.run(
            ["java", "-Xmx512m", "-jar", str(jar), "-o", "smi"],
            input="".join(name + "\n" for _, name, _ in rows),
            text=True,
            capture_output=True,
            check=True,
            timeout=180,
        ).stdout

        def canonical(s):
            m = Chem.MolFromSmiles(s)
            require(m is not None, "unreadable name result")
            return Chem.MolToSmiles(m)

        for (word, _, smiles), trial in zip(rows, parsed.splitlines(), strict=True):
            require(
                canonical(trial) == canonical(smiles), f"round trip failed at {word}"
            )
        (out / "opsin.smi").write_text(parsed)
        report["opsin_2.10.0_matches"] = len(rows)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", type=Path)
    parser.add_argument("--export", type=Path)
    parser.add_argument(
        "--opsin", type=Path, help="OPSIN CLI 2.10.0 jar with dependencies"
    )
    args = parser.parse_args()
    data = json.loads(args.points.read_text())
    with TemporaryDirectory() as temp:
        out = args.export or Path(temp) / "molecules"
        out.mkdir(parents=True)
        report = {
            "rdkit": rdBase.rdkitVersion,
            "plans": plan_checks(out),
            "six": export_set("six", flexible_six.witnesses(), out),
        }
        for name in ("individual", "shared"):
            report[name] = export_set(
                name, ring.certificate(data, name == "shared")[1], out
            )
        report["names"] = name_checks(out, args.opsin)
        report["first_difference"] = methyl_checks()
        print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
