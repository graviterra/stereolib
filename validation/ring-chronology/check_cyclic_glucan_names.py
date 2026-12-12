"""Read cyclic hexopyranose names with OPSIN and compare complete stereographs.

The three independent public controls come from PubChem PUG REST
/rest/pug/compound/cid/444913,444041,5287407/property/Title,IUPACName,SMILES,InChIKey/JSON.
Use --pubchem to select a saved response and --opsin-jar for the 2.10.0 CLI.
"""

import argparse
import csv
import json
import subprocess
import sys
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from pathlib import Path

from check_glucopyranose_tree_cip import network_molecule
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from cyclic_glucan_name import cyclic_glucan_name, cyclic_hexopyranose_name

EXPORT = ROOT / "docs/papers/data/cyclic-glucan-names"
JAR_HASH = "300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45"
PUBLIC_LENGTHS = {444913: 6, 444041: 7, 5287407: 8}


@dataclass
class Case:
    label: str
    configuration: str
    name: str
    molecule: Chem.Mol


def scaffold(n, inversions):
    edges = [(i, (i + 1) % n, 4) for i in range(n)]
    return network_molecule(n, edges, inversions, ())


def glucose_case(label, hands, anomers):
    # Reflection reverses all five local configurations; anomer exchange only C1.
    inversions = [
        (i, j)
        for i, (h, a) in enumerate(zip(hands, anomers, strict=True))
        for j in range(1, 6)
        if (h == "L") != (j == 1 and a == "b")
    ]
    mol, _ = scaffold(len(hands), inversions)
    return Case(label, f"{hands}/{anomers}", cyclic_glucan_name(hands, anomers), mol)


def epimer_case(label, masks):
    # Build a graph from local inversions first; then read the CIP words from it.
    inversions = [
        (i, j)
        for i, mask in enumerate(masks)
        for j in range(1, 6)
        if mask & (1 << (j - 1))
    ]
    mol, ids = scaffold(len(masks), inversions)
    rdCIPLabeler.AssignCIPLabels(mol)
    words = [
        "".join(
            mol.GetAtomWithIdx(ids[i, 6 - j]).GetProp("_CIPCode") for j in range(1, 6)
        )
        for i in range(len(masks))
    ]
    return Case(label, "/".join(words), cyclic_hexopyranose_name(words), mol)


def public_controls(path):
    rows = json.loads(path.read_text())["PropertyTable"]["Properties"]
    assert {r["CID"] for r in rows} == set(PUBLIC_LENGTHS) and len(rows) == 3
    cases = []
    for row in rows:
        cid = row["CID"]
        n = PUBLIC_LENGTHS[cid]
        public_mol = Chem.MolFromSmiles(row["SMILES"])
        assert Chem.MolToInchiKey(public_mol) == row["InChIKey"]
        example = glucose_case(f"writer-for-CID-{cid}", "D" * n, "a" * n)
        assert Chem.MolToSmiles(example.molecule) == Chem.MolToSmiles(public_mol)
        # PubChem's plain-text field flattens the secondary-bridge superscripts.
        assert example.name.replace("^", "") == row["IUPACName"]
        cases.extend(
            (
                Case(f"PubChem-CID-{cid}", row["Title"], row["IUPACName"], public_mol),
                example,
            )
        )
    return cases


def cases_for_replay(pubchem):
    cases = public_controls(pubchem)
    states = ("Da", "Db", "La", "Lb")
    for letters in product(states, repeat=4):
        hands, anomers = map("".join, zip(*letters))
        cases.append(glucose_case("four-residue", hands, anomers))

    # Each of the four states occurs twice. Reversal and reflection preserve
    # all four individual counts but give four distinct oriented stereographs.
    hands, anomers = "DDLDLLLD", "aaabbabb"
    mirror = hands.translate(str.maketrans("DL", "LD"))
    for direction, h, a in [
        ("forward", hands, anomers),
        ("reverse", hands[::-1], anomers[::-1]),
        ("mirror", mirror, anomers),
        ("reverse-mirror", mirror[::-1], anomers[::-1]),
    ]:
        for k in range(len(h)):
            cases.append(glucose_case(direction, h[k:] + h[:k], a[k:] + a[:k]))

    # Exercise each local centre and every five-bit inversion mask, in contexts
    # whose other residues need not have the glucose relative configuration.
    for mask in range(32):
        cases.append(epimer_case("five-centre-epimer", (mask, 5, 14, 19, 27)))
    for n in range(2, 17):
        cases.append(
            epimer_case(
                "mixed-epimer-cycle", tuple((11 * i + 3) % 32 for i in range(n))
            )
        )
    return cases


def read_names(jar, cases):
    if sha256(jar.read_bytes()).hexdigest() != JAR_HASH:
        raise ValueError("Expected the OPSIN 2.10.0 CLI release jar")
    names = list(dict.fromkeys(case.name for case in cases))
    run = subprocess.run(
        ["java", "-Xmx256m", "-jar", str(jar), "-osmi"],
        input="\n".join(names) + "\n",
        capture_output=True,
        text=True,
        check=True,
        timeout=180,
    )
    output = run.stdout.splitlines()
    if len(output) != len(names) or not all(output):
        raise AssertionError(
            f"OPSIN failed to return a structure for every name: {run.stderr}"
        )
    return dict(zip(names, output, strict=True))


def compare(cases, observed):
    groups = {}
    rows = []
    for case in cases:
        wire = observed[case.name]
        parsed = Chem.MolFromSmiles(wire)
        assert parsed is not None, (case.label, case.configuration)
        wanted = Chem.MolToSmiles(case.molecule)
        assert Chem.MolToSmiles(parsed) == wanted, (
            case.label,
            case.configuration,
            case.name,
        )
        assert parsed.HasSubstructMatch(case.molecule, useChirality=True)
        groups.setdefault(case.label, set()).add(wanted)
        rows.append((case.label, case.configuration, case.name, wire, wanted))
    assert len(groups["four-residue"]) == 70
    assert len({case.name for case in cases if case.label == "four-residue"}) == 70
    transforms = [groups[k] for k in ("forward", "reverse", "mirror", "reverse-mirror")]
    assert (
        all(len(group) == 1 for group in transforms)
        and len(set.union(*transforms)) == 4
    )
    for label in ("forward", "reverse", "mirror", "reverse-mirror"):
        assert len({case.name for case in cases if case.label == label}) == 1
    assert len(groups["five-centre-epimer"]) == 32
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", type=Path, required=True)
    parser.add_argument(
        "--pubchem", type=Path, default=EXPORT / "pubchem-cyclodextrins.json"
    )
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    cases = cases_for_replay(args.pubchem)
    observed = read_names(args.opsin_jar, cases)
    rows = compare(cases, observed)
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        with (args.export / "name-readbacks.tsv").open(
            "w", encoding="utf-8", newline=""
        ) as stream:
            table = csv.writer(stream, delimiter="\t", lineterminator="\n")
            table.writerow(
                (
                    "panel",
                    "input",
                    "name",
                    "opsin_smiles",
                    "independent_canonical_smiles",
                )
            )
            table.writerows(rows)
    print(
        f"OPSIN 2.10.0, RDKit {rdBase.rdkitVersion}: {len(rows)} round trips, "
        f"{len(observed)} distinct names; verified all three native cyclodextrin controls."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this validation with assertions enabled.")
    main()
