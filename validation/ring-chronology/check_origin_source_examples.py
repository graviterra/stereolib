"""Reconstruct both worked P-92.2.2 examples and rank their disputed ligands."""

import argparse
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_rule1a_reporter import ReporterLimit, compare_carriers, from_smiles

# Indices in the pinned OPSIN output, not nomenclature locants.
CASES = (
    ("(1S)-1-(bicyclo[2.2.2]octan-1-yl)-4-cyclopropyl-2,2-bis(2-cyclopropylethyl)butan-1-ol",
     "C12(CCC(CC1)CC2)[C@H](C(CCC2CC2)(CCC2CC2)CCC2CC2)O", 8, (0, 9), 0, 7, "S"),
    ("(1S,5R)-bicyclo[3.1.0]hex-2-ene", "[C@H]12C=CC[C@@H]2C1", 4, (3, 5), 5, 3, "R"),
)
OPSIN_SHA = "300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45"


def run(out, jar):
    if jar is not None:
        assert sha256(jar.read_bytes()).hexdigest() == OPSIN_SHA
        result = subprocess.run(["java", "-jar", str(jar), "-osmi"],
                                input="".join(c[0] + "\n" for c in CASES),
                                text=True, capture_output=True, check=True)
        assert result.stdout.splitlines() == [c[1] for c in CASES]
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(("source_name", "source_SMILES", "source_hand", "focus", "ports", "senior",
                     "sphere", "reporter_hand", "reporter_SMILES"))
    for name, smiles, focus, ports, senior, sphere, expected in CASES:
        m = from_smiles(smiles)
        rdCIPLabeler.AssignCIPLabels(m)
        assert m.GetAtomWithIdx(focus).GetProp("_CIPCode") == expected
        for pair in (ports, ports[::-1]):
            assert compare_carriers(m, focus, pair).status == "rule_1a_tie"
            r = compare_carriers(m, focus, pair, origins=True)
            assert (r.status, r.senior, r.sphere) == ("strict_centres_1b", senior, sphere)
            assert r.clockwise == ("R" if senior == pair[0] else "S")
            rebuilt = Chem.MolFromSmiles(r.reporter_smiles)
            rdCIPLabeler.AssignCIPLabels(rebuilt)
            assert [a.GetProp("_CIPCode") for a in rebuilt.GetAtoms()
                    if a.HasProp("_CIPCode")] == [r.clockwise]
            writer.writerow((name, smiles, expected, focus, ",".join(map(str, pair)),
                             r.senior, r.sphere, r.clockwise, r.reporter_smiles))
    m = from_smiles(CASES[0][1])
    assert compare_carriers(m, 8, (0, 25), origins=True).senior == 25
    # At this budget the undecorated reporter fits but the origin encoding does not.
    from alkene_rule1a_reporter import _probe
    base, full = _probe(Chem.AddHs(m), 8, (0, 9), 30, 10000)
    assert full
    try:
        compare_carriers(m, 8, (0, 9), origins=True, max_atoms=base.GetNumAtoms())
    except ReporterLimit:
        pass
    else:
        raise AssertionError("The decorated reporter exceeded the atom budget")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", required=True, type=Path)
    parser.add_argument("--opsin", type=Path)
    args = parser.parse_args()
    with args.export.open("w", newline="") as out:
        run(out, args.opsin)
