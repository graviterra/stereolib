"""Replay the held-out Glc1Man9GlcNAc2 prediction and its single-letter interventions."""

import argparse
import gzip
import hashlib
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

from check_glucan_external_records import (
    DATA,
    different_sites,
    rooted_sites,
    sugar_rings,
)
from check_glucan_prefix_scope import OPSIN, canonical, motif
from rdkit import Chem
from rdkit.Chem import rdMolDescriptors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", type=Path, help="reparse all 60 input names")
    args = parser.parse_args()
    stem = "pubchem-monoglucosyl-71297292"
    (source,) = json.loads((DATA / (stem + ".json")).read_text())["PropertyTable"][
        "Properties"
    ]
    src, name = source["SMILES"], source["IUPACName"]
    assert source["CID"] == 71297292
    untouched = (DATA / (stem + ".opsin.smi")).read_text().strip()
    m, q = map(Chem.MolFromSmiles, (src, untouched))
    assert len(sugar_rings(m)) == 12
    assert (
        rdMolDescriptors.CalcMolFormula(m)
        == source["MolecularFormula"]
        == "C76H128N2O61"
    )
    assert [
        source[k]
        for k in (
            "AtomStereoCount",
            "DefinedAtomStereoCount",
            "UndefinedAtomStereoCount",
        )
    ] == [60, 59, 1]
    assert Chem.MolToInchiKey(m) == source["InChIKey"] == "OYKAKPUDUALZCM-GTOGSOLXSA-N"
    assert Chem.MolToInchiKey(q) == "OYKAKPUDUALZCM-JDBYYGAGSA-N"
    target, other = (4, 4, 6, 3), (4, 4, 3, 2)
    assert different_sites(src, untouched) == {(target, 1): ((1, "R"), (-1, "S"))}
    for mol, r, s in ((m, 27, 32), (q, 26, 33)):
        assert Counter(v[1] for v in rooted_sites(mol).values()) == {
            "R": r,
            "S": s,
            "?": 1,
        }
    controls = json.loads((DATA / "pubchem-prefix-scope.json").read_text())["pubchem"]
    by_id = {x["CID"]: x for x in controls}
    for cid, p in ((91858407, target), (25194049, other)):
        x = by_id[cid]
        assert canonical(x["SMILES"]) == canonical(x["opsin_2_10_smi"])
        cm = Chem.MolFromSmiles(x["SMILES"])
        short = (p[-1],)
        assert motif(cm, short) == motif(m, p)
        assert rooted_sites(cm)[short, 1] == rooted_sites(m)[p, 1] == (1, "R")

    offsets = [match.start(1) for match in re.finditer(r"\d+([RS])(?=[,)])", name)]
    outputs = (
        gzip.decompress((DATA / (stem + "-single-swaps.smi.gz")).read_bytes())
        .decode()
        .splitlines()
    )
    assert len(offsets) == len(outputs) == 59
    if args.opsin_jar:
        assert hashlib.sha256(args.opsin_jar.read_bytes()).hexdigest() == OPSIN
        edits = [
            name[:i] + ("R" if name[i] == "S" else "S") + name[i + 1 :] for i in offsets
        ]
        run = subprocess.run(
            ["java", "-Xmx256m", "-jar", str(args.opsin_jar), "-osmi"],
            input="\n".join([name, *edits]) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )
        assert run.stdout.splitlines() == [untouched, *outputs]
    exact = []
    for i, output in zip(offsets, outputs, strict=True):
        delta = different_sites(untouched, output)
        assert len(delta) == 1
        if canonical(output) == canonical(src):
            assert not different_sites(src, output)
            assert Chem.MolToInchi(Chem.MolFromSmiles(output)) == Chem.MolToInchi(m)
            exact.append(i)
    assert exact == [358] and name[357:359] == "2S"
    print(
        "CID 71297292, 12 residues. Predicted and observed one C1 reversal at (4,4,6,3), R to S. "
        "All 58 other assigned sites agree, and reducing C1 remains unspecified. "
        "Exactly one of 59 single-letter edits restores the record: offset 358, 2S to 2R."
    )


if __name__ == "__main__":
    main()
