"""Replay the branched ring disagreement under frame-preserving redrawings.

Supply a stock core, Guava and MixedRingOrderOracle on --classpath. Optional
--output writes the adapter's portable TSV input and per-case physical readings.
"""

import argparse
import ast
import random
import subprocess
from collections import Counter
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

from check_branched_reference_series import scaffold
from check_branched_twin_forks import DOUBLE, molecule, stock_row
from check_two_ring_alkene_hands import read
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

LEFT = ((1, 1, 1), (1, 1, 0))
RIGHT = ((1, 0, 1), (1, 1, 0))


def mapped_key(graph, ids):
    copy = Chem.Mol(graph)
    for atom, original in zip(copy.GetAtoms(), ids, strict=True):
        atom.SetAtomMapNum(original + 1)
    return Chem.MolToSmiles(copy)


def depictions(mol):
    identity = list(range(mol.GetNumAtoms()))
    shuffled = identity.copy()
    random.Random(20261209).shuffle(shuffled)
    Chem.SetDoubleBondNeighborDirections(mol)
    reference = mapped_key(mol, identity)
    for order_name, order in (
        ("input", identity),
        ("reverse", identity[::-1]),
        ("shuffle", shuffled),
    ):
        graph = Chem.RenumberAtoms(mol, order)
        Chem.SetDoubleBondNeighborDirections(graph)
        if mapped_key(graph, order) != reference:
            raise ValueError("Renumbering changed a mapped stereo frame")
        yield order_name, graph
        drawing = Chem.MolToSmiles(graph, canonical=False)
        atom_order = ast.literal_eval(graph.GetProp("_smilesAtomOutputOrder"))
        restored = Chem.MolFromSmiles(drawing)
        # Recover the explicitly drawn carrier pair for the stock frame export.
        Chem.SetBondStereoFromDirections(restored)
        if mapped_key(restored, [order[i] for i in atom_order]) != reference:
            raise ValueError("SMILES round trip changed a mapped stereo frame")
        yield order_name + "-smiles", restored


def stock_labels(frames, classpath):
    # Expose the stock adapter's actual output, then verify every discovered
    # letter with the unchanged adapter. No change to classification code.
    path = Path(__file__).with_name("MixedRingOrderOracle.java")
    source = path.read_text()
    marker = "        if (!fields[6].equals(actual))"
    if source.count(marker) != 1:
        raise ValueError("Cannot locate the stock adapter output check")
    source = source.replace(
        marker,
        '        System.out.println(name + "\t" + actual);\n'
        "        fields[6] = actual;\n" + marker,
    )
    with TemporaryDirectory() as directory:
        reporter = Path(directory) / path.name
        reporter.write_text(source)
        subprocess.run(
            ["javac", "-cp", classpath, "-d", directory, str(reporter)], check=True
        )
        run = subprocess.run(
            ["java", "-cp", directory + ":" + classpath, "MixedRingOrderOracle"],
            input=frames,
            text=True,
            stdout=subprocess.PIPE,
            check=True,
        )
    return dict(row.split("\t") for row in run.stdout.splitlines() if "\t" in row)


def stock_order_controls(witness):
    fields = witness.split("\t")
    rows = []
    for name in ("original", "tetra-order", "bond-order", "atom-ids"):
        row = fields.copy()
        row[0] = name
        if name == "tetra-order":
            row[4] = ";".join(reversed(row[4].split(";")))
        if name == "bond-order":
            row[2] = ",".join(reversed(row[2].split(",")))
        if name == "atom-ids":
            atoms = row[1].split(",")
            row[1] = ",".join(reversed(atoms))
            # Index columns in the bond, alkene, tetrahedral and focus fields.
            for column, width, sep in (
                (2, 2, ","),
                (3, 4, ";"),
                (4, 5, ";"),
                (5, 2, ","),
            ):
                records = []
                for record in row[column].split(sep):
                    parts = record.split(":")
                    ids = [str(len(atoms) - 1 - int(i)) for i in parts[:width]]
                    records.append(":".join(ids + parts[width:]))
                row[column] = sep.join(records)
        rows.append("\t".join(row))
    return rows


def anchored_controls():
    """Apply identical order perturbations to each saved cis/equal-parity graph."""
    frames = []
    drawings = ["family\tsize\tdepiction\tpublic\tRDKit\tcanonical-SMILES"]
    for family, size, expected in (
        ("threshold", 3, "E"),
        ("threshold", 4, "Z"),
        ("threshold", 5, "Z"),
        ("fork-F", 10, "E"),
        ("alkyl", 1, "E"),
    ):
        graph, ends = scaffold(size, family, False, True)
        original = StringIO()
        stock_row(original, "input", graph, ends, None)
        for row in stock_order_controls(original.getvalue().rstrip("\n")):
            order = row.split("\t", 1)[0]
            stock_expected = "Z" if order == "tetra-order" else expected
            label = f"{family}-{size}-{order}"
            _, fields = row.split("\t", 1)
            frames.append((f"{label}\t{fields}", stock_expected))
        if family == "alkyl":
            continue
        for name, drawing in depictions(graph):
            (axis,) = (b for b in drawing.GetBonds() if b.GetBondType() == DOUBLE)
            public = read(drawing, bond_index=axis.GetIdx()).descriptor
            labelled = Chem.Mol(drawing)
            rdCIPLabeler.AssignCIPLabels(labelled)
            rdkit = labelled.GetBondWithIdx(axis.GetIdx()).GetProp("_CIPCode")
            expected_rdkit = (
                "E" if expected == "E" and name == "reverse-smiles" else "Z"
            )
            if (public, rdkit) != (expected, expected_rdkit):
                raise ValueError(
                    f"{family} {size} {name}: public={public}, RDKit={rdkit}"
                )
            drawings.append(
                "\t".join(
                    (family, str(size), name, public, rdkit, Chem.MolToSmiles(drawing))
                )
            )
    return frames, drawings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--classpath", required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if rdBase.rdkitVersion != "2025.09.6":
        raise ValueError(
            f"This archived regression requires RDKit 2025.09.6, got {rdBase.rdkitVersion}"
        )
    frames = StringIO()
    rdkit_examples = ["depiction\tRDKit\tSMILES"]
    records = []
    readings = ["case\tRDKit\tstock\tisomeric_SMILES"]
    keys = set()
    counts = Counter()
    for opposite in (False, True):
        for cis in (True, False):
            reference_key = None
            for mask in range(16):
                swaps = tuple(i for i in range(4) if mask & (1 << i))
                mol, _, _ = molecule(LEFT, RIGHT, opposite, swaps, cis)
                for depiction, graph in depictions(mol):
                    name = (
                        f"opposite{int(opposite)}-cis{int(cis)}-mask{mask}-{depiction}"
                    )
                    key = Chem.MolToSmiles(graph)
                    if reference_key is None:
                        reference_key = key
                    if key != reference_key:
                        raise ValueError(f"{name} changed the canonical stereo drawing")
                    (axis,) = (b for b in graph.GetBonds() if b.GetBondType() == DOUBLE)
                    if read(graph, bond_index=axis.GetIdx()).descriptor is not None:
                        raise ValueError(
                            f"{name}: original H scaffold received a public assignment"
                        )
                    ends = (axis.GetBeginAtomIdx(), axis.GetEndAtomIdx())
                    labelled = Chem.Mol(graph)
                    rdCIPLabeler.AssignCIPLabels(labelled)
                    rdkit = labelled.GetBondBetweenAtoms(*ends).GetProp("_CIPCode")
                    if (
                        not opposite
                        and cis
                        and mask == 0
                        and depiction in ("input", "reverse")
                    ):
                        drawing = Chem.MolToSmiles(graph, canonical=False)
                        parsed = Chem.MolFromSmiles(drawing)
                        for obj in (*parsed.GetAtoms(), *parsed.GetBonds()):
                            obj.ClearProp("_CIPCode")
                        rdCIPLabeler.AssignCIPLabels(parsed)
                        (focus,) = (
                            b for b in parsed.GetBonds() if b.GetBondType() == DOUBLE
                        )
                        code = focus.GetProp("_CIPCode")
                        if code != {"input": "Z", "reverse": "E"}[depiction]:
                            raise ValueError(
                                f"{depiction}: archived RDKit SMILES now gives {code}"
                            )
                        rdkit_examples.append(f"{depiction}\t{code}\t{drawing}")
                    stock_row(frames, name, graph, ends, None)
                    records.append((name, opposite, cis, rdkit, key))
            keys.add(reference_key)
    if len(keys) != 4:
        raise ValueError(
            "The three stereochemical controls must differ from the witness"
        )
    rows = frames.getvalue().splitlines()
    controls = stock_order_controls(rows[0])
    anchored, drawings = anchored_controls()
    all_rows = rows + controls + [row for row, _ in anchored]
    observed = stock_labels("\n".join(all_rows) + "\n", args.classpath)
    verified = StringIO()
    for row, (name, opposite, cis, rdkit, key) in zip(rows, records, strict=True):
        stock = observed[name]
        print(row.rsplit("\t", 1)[0], stock, sep="\t", file=verified)
        readings.append(f"{name}\t{rdkit}\t{stock}\t{key}")
        counts[opposite, cis, rdkit, stock] += 1
    expected_counts = {
        (False, True, "Z", "E"): 64,
        (False, True, "Z", "Z"): 16,
        (False, True, "E", "Z"): 16,
        (False, False, "E", "Z"): 64,
        (False, False, "E", "E"): 16,
        (False, False, "Z", "E"): 16,
        (True, True, "Z", "Z"): 96,
        (True, False, "E", "E"): 96,
    }
    if counts != expected_counts:
        raise ValueError(f"Original H scaffold regression: {counts}")
    anchored_frames = StringIO()
    for row, expected in anchored:
        name = row.split("\t", 1)[0]
        stock = observed[name]
        if stock != expected:
            raise ValueError(f"{name}: stock expected {expected}, got {stock}")
        print(row.rsplit("\t", 1)[0], stock, sep="\t", file=anchored_frames)
    control_frames = StringIO()
    for row in controls:
        name = row.split("\t", 1)[0]
        stock = observed[name]
        expected = {
            "original": "E",
            "tetra-order": "Z",
            "bond-order": "E",
            "atom-ids": "E",
        }[name]
        if stock != expected:
            raise ValueError(
                f"H scaffold {name}: stock expected {expected}, got {stock}"
            )
        print(row.rsplit("\t", 1)[0], stock, sep="\t", file=control_frames)
        print(f"stock {name} = {stock}")
    subprocess.run(
        ["java", "-cp", args.classpath, "MixedRingOrderOracle"],
        input=verified.getvalue()
        + control_frames.getvalue()
        + anchored_frames.getvalue(),
        text=True,
        check=True,
    )
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / "anchored-order.tsv").write_text(anchored_frames.getvalue())
        (args.output / "anchored-drawings.tsv").write_text("\n".join(drawings) + "\n")
        (args.output / "rdkit-smiles.tsv").write_text("\n".join(rdkit_examples) + "\n")
        (args.output / "stock-order-controls.tsv").write_text(control_frames.getvalue())
        (args.output / "frames.tsv").write_text(verified.getvalue())
        (args.output / "readings.tsv").write_text("\n".join(readings) + "\n")
    print(
        "Public reader withheld all 384 H-scaffold assignments; checked 24 anchored drawings."
    )
    print(f"RDKit {rdBase.rdkitVersion}; {len(keys)} canonical isomeric keys")
    for (opposite, cis, rdkit, stock), n in counts.items():
        print(f"opposite={opposite} cis={cis}: RDKit {rdkit}, stock {stock}, n={n}")


if __name__ == "__main__":
    main()
