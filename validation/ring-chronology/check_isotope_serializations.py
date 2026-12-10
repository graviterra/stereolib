"""Replay equivalent tetrahedral SMILES in RDKit and the pinned whole-molecule CDK/Centres.

All permutations retain the same physical tetrahedron. Every row must give the
same canonical isomeric SMILES as the other rows of its series, including
after reversing the atom numbering. The independent fresh pair calls check the
relation through Rule 1b and after adding Rule 2 on the physical graph.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from itertools import combinations, permutations
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_rule1a_reporter import from_smiles
from centres_isotope_order import compare_many, JAR_SHA256


# Use CDK's SMILES parser, its own coordinates of the stereoelement and the
# complete stock labeller. Nothing is exported from RDKit to this adapter.
CDK_LABELS = """
import com.simolecule.centres.*;
import org.openscience.cdk.graph.Cycles;
import org.openscience.cdk.silent.SilentChemObjectBuilder;
import org.openscience.cdk.smiles.SmilesParser;
import java.io.*;
class SerializationLabels {
    public static void main(String[] args) throws Exception {
        var parser = new SmilesParser(SilentChemObjectBuilder.getInstance());
        try (var input = new BufferedReader(new InputStreamReader(System.in))) {
            String line;
            while ((line = input.readLine()) != null) {
                String[] fields = line.split("\t", -1);
                var graph = parser.parseSmiles(fields[0]);
                int index = Integer.parseInt(fields[2]);
                Cycles.markRingAtomsAndBonds(graph);
                CdkLabeller.label(graph);
                Object result;
                if (fields[1].equals("atom")) result = graph.getAtom(index).getProperty(BaseMol.CIP_LABEL_KEY);
                else if (fields[1].equals("bond")) result = graph.getBond(index).getProperty(BaseMol.CIP_LABEL_KEY);
                else throw new IllegalArgumentException("Expected an atom or bond");
                System.out.println(result == null ? "-" : result.toString());
            }
        }
    }
}
"""


def series():
    three = ("N=C1C=C1", "N=C1[12CH]=C1", "N=C1[13CH]=[13CH]1")
    yield "three-plus-pyridyl", "ABC", three, "c1ccccn1", "", (1, -1, 1), 0
    unseeded = (three[0], "N=C1C([2H])=C1", *three[1:])
    cycle = (-1, 1, -1, 1, -1, 1)  # AD, AB, AC, DB, DC, BC
    yield "four-free-pyridine", "ADBC", unseeded, "", ".n1ccccc1", cycle, 12
    for mass in (13, 14, 15):
        conn = ("N=C1C(c2ccccn2)=C1", "N=C1C(c2ccccn2)=C1[2H]",
                "N=C1[12C](c2ccccn2)=C1", f"N=C1[{mass}C](c2ccccn2)=[{mass}CH]1")
        signs = cycle if mass < 15 else (*cycle[:-1], -1)
        yield f"four-pyridyl-C{mass}", "ADBC", conn, "", "", signs, 12 if mass < 15 else 0
    six = ("N=C1C(c2ccccn2)=CC(=O)C=C1", "N=C1C(c2ccccn2)=CC(=O)C=C1[2H]",
           "N=C1[12C](c2ccccn2)=CC(=O)C=C1", "N=C1[13C](c2ccccn2)=CC(=O)C=[13CH]1")
    yield "four-pyridyl-quinone-imine", "ADBC", six, "", "", cycle, 12


def rows(label, names, arms, fourth, spectator):
    canonical = None
    for order in permutations(range(len(arms))):
        inversions = sum(a > b for a, b in combinations(order, 2))
        head = "[C@@]" if inversions % 2 else "[C@]"
        ligands = [arms[i] for i in order]
        if fourth:
            ligands.append(fourth)
        smiles = head + "".join(f"({arm})" for arm in ligands[:3]) + ligands[3] + spectator
        mol = from_smiles(smiles)
        if canonical is None:
            canonical = Chem.MolToSmiles(mol)
        assert Chem.MolToSmiles(mol) == canonical
        reversed_mol = Chem.RenumberAtoms(mol, list(reversed(range(mol.GetNumAtoms()))))
        assert Chem.MolToSmiles(reversed_mol) == canonical
        for atom in mol.GetAtoms():
            if atom.HasProp("_CIPCode"):
                atom.ClearProp("_CIPCode")
        rdCIPLabeler.AssignCIPLabels(mol)
        assert mol.GetAtomWithIdx(0).GetProp("_CIPCode") == "S"
        yield label, "".join(names[i] for i in order), smiles, canonical, "S"


def whole_centres(records, jar):
    return whole_centres_labels([(r[2], "atom", 0) for r in records], jar)


def whole_centres_labels(targets, jar):
    """Read one zero-based atom or bond descriptor from each supplied SMILES."""

    with TemporaryDirectory(prefix="isotope-serializations-") as temp:
        work = Path(temp)
        data = Path(jar).read_bytes()
        if sha256(data).hexdigest() != JAR_SHA256:
            raise ValueError("Expected the pinned Centres 1.0 executable jar")
        (work / "centres.jar").write_bytes(data)
        (work / "SerializationLabels.java").write_text(CDK_LABELS)
        run = subprocess.run(["java", "-Xmx256m", "-cp", "centres.jar", "SerializationLabels.java"],
                             input="".join(f"{s}\t{kind}\t{idx}\n" for s, kind, idx in targets),
                             capture_output=True, cwd=work, check=True, text=True)
        return run.stdout.splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--centres-jar", type=Path, default=os.environ.get("CENTRES_JAR"))
    parser.add_argument("--output", type=Path, help="write all serialized inputs and measured labels as TSV")
    args = parser.parse_args()
    if not args.centres_jar:
        parser.error("Supply --centres-jar or CENTRES_JAR")
    records, queries, expected = [], [], []
    expected_r = {}
    for label, names, arms, fourth, spectator, signs, count in series():
        group = list(rows(label, names, arms, fourth, spectator))
        records.extend(group)
        expected_r[label] = count
        first = from_smiles(group[0][2])
        ports = [a.GetIdx() for a in first.GetAtomWithIdx(0).GetNeighbors()][:len(names)]
        for pair, sign in zip(combinations(ports, 2), signs, strict=True):
            queries.append((first, 0, pair))
            expected.append((0, sign))
    ranks = compare_many(queries, centres_jar=args.centres_jar)
    assert [(r.before, r.after) for r in ranks] == expected
    measured = list(zip(records, whole_centres(records, args.centres_jar), strict=True))
    for label, count in expected_r.items():
        labels = {r[1]: descriptor for r, descriptor in measured if r[0] == label}
        assert Counter(labels.values()) == Counter({"R": count, "S": len(labels) - count}), (label, labels)
        if count:
            assert labels["ADBC"] == "R" and labels["ADCB"] == "S", label
        print(f"{label}: {len(labels)} equivalent inputs, Centres {count} R / {len(labels)-count} S, RDKit all S")
    if args.output:
        with args.output.open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(("series", "order", "input_smiles", "canonical_isomeric_smiles", "rdkit", "centres"))
            writer.writerows((*r, descriptor) for r, descriptor in measured)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
