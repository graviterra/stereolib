"""Replay an eight-name human milk oligosaccharide panel against pinned PubChem structures."""

import argparse
import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path

from rdkit import Chem

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/glycan-public-panel"
OPSIN = "300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45"
CIDS = (170484, 16216990, 123914, 643987, 440993, 121853, 16219579, 168012)
UNSPEC = Chem.ChiralType.CHI_UNSPECIFIED
CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def compare(reference, output):
    """Return atom-level disagreements along the unique constitutional mapping in this panel."""
    if not output:
        return "parser failure", []
    query = Chem.MolFromSmiles(output)
    assert query is not None, "invalid parser SMILES"
    if Chem.MolToSmiles(reference, False) != Chem.MolToSmiles(query, False):
        return "different constitution", []
    maps = query.GetSubstructMatches(
        reference, useChirality=False, uniquify=False, maxMatches=2
    )
    assert len(maps) == 1, (
        "these panel records require a unique heavy-atom correspondence"
    )
    (order,) = maps
    delta = []
    for m in (reference, query):
        assert not any(
            b.GetStereo() != Chem.BondStereo.STEREONONE for b in m.GetBonds()
        )
    for ref in reference.GetAtoms():
        i = ref.GetIdx()
        read = query.GetAtomWithIdx(order[i])
        a, b = ref.GetChiralTag(), read.GetChiralTag()
        assert a in (UNSPEC, CW, CCW) and b in (UNSPEC, CW, CCW)
        if UNSPEC in (a, b):
            if a != b:
                delta.append((i, "assigned/unspecified"))
            continue
        # Transport the source neighbour order into the parsed atom numbering.
        # An implicit H, when present, is last in both tetrahedral tag frames.
        mapped = [order[n.GetIdx()] for n in ref.GetNeighbors()]
        observed = [n.GetIdx() for n in read.GetNeighbors()]
        perm = [observed.index(j) for j in mapped]
        odd = sum(x > y for k, x in enumerate(perm) for y in perm[k + 1 :]) % 2
        if (a != b) != bool(odd):
            delta.append((i, "opposite assigned configuration"))
    assert (not delta) == (Chem.MolToSmiles(reference) == Chem.MolToSmiles(query))
    return ("stereo discrepancy" if delta else "identical"), delta


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--opsin-jar", type=Path, help="reparse all eight unedited names"
    )
    args = parser.parse_args()
    manifest = json.loads((DATA / "manifest.json").read_text())
    selected = (
        (DATA / "selection.txt")
        .read_text()
        .split("in order:\n")[1]
        .split("Include every query")[0]
        .splitlines()
    )
    assert [q for q, _, _ in manifest] == selected and len(selected) == 8
    records = []
    for k, ((_, _, ids), cid) in enumerate(zip(manifest, CIDS, strict=True), 1):
        (r,) = json.loads((DATA / f"{k}.json").read_text())["PropertyTable"][
            "Properties"
        ]
        assert ids == [cid] and r["CID"] == cid
        records.append(r)
    names = (DATA / "names.txt").read_text().splitlines()
    outputs = (DATA / "opsin-2.10.0.smi").read_text().splitlines()
    assert names == [r["IUPACName"] for r in records]
    if args.opsin_jar:
        assert hashlib.sha256(args.opsin_jar.read_bytes()).hexdigest() == OPSIN
        run = subprocess.run(
            ["java", "-Xmx256m", "-jar", str(args.opsin_jar), "-osmi"],
            input="\n".join(names) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
        assert run.stdout.splitlines() == outputs
    counts = Counter()
    for r, output in zip(records, outputs, strict=True):
        ref = Chem.MolFromSmiles(r["SMILES"])
        assert Chem.MolToInchiKey(ref) == r["InChIKey"]
        stereo = Chem.FindPotentialStereo(ref)
        assert all(s.type == Chem.StereoType.Atom_Tetrahedral for s in stereo)
        assigned = sum(s.specified == Chem.StereoSpecified.Specified for s in stereo)
        assert assigned == r["DefinedAtomStereoCount"]
        assert len(stereo) - assigned == r["UndefinedAtomStereoCount"]
        result, delta = compare(ref, output)
        counts[result] += 1
        assert not delta and result == "identical"
        assert Chem.MolToInchi(ref) == Chem.MolToInchi(Chem.MolFromSmiles(output))
        print(
            r["CID"],
            result,
            assigned,
            "assigned",
            len(stereo) - assigned,
            "unspecified",
        )
    assert counts == {"identical": 8}
    assert sum(r["DefinedAtomStereoCount"] for r in records) == 144
    assert sum(r["UndefinedAtomStereoCount"] for r in records) == 2

    # Exercise distinct failure modes on the first panel structure without changing any record.
    control = Chem.MolFromSmiles(records[0]["SMILES"])
    atom = next(a for a in control.GetAtoms() if a.GetChiralTag() != UNSPEC)
    i = atom.GetIdx()
    edited = Chem.Mol(control)
    edited.GetAtomWithIdx(i).InvertChirality()
    assert compare(control, Chem.MolToSmiles(edited))[1] == [
        (i, "opposite assigned configuration")
    ]
    edited.GetAtomWithIdx(i).SetChiralTag(UNSPEC)
    assert compare(control, Chem.MolToSmiles(edited))[1] == [
        (i, "assigned/unspecified")
    ]
    assert compare(control, "")[0] == "parser failure"
    assert compare(control, "CC")[0] == "different constitution"


if __name__ == "__main__":
    main()
