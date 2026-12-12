"""Audit the RDKit random SMILES writer on the 24 directed walks of an indexed triene.

With RDKit, --write TABLE generates a tab-separated traversal atlas. With
openbabel-wheel, --read TABLE independently decodes the flanking carbon
geometry in those strings. Each mode can run in its own Python environment.
"""
import argparse
import csv
import json
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

PATTERNS = tuple(map("".join, product("EZ?", repeat=3)))
WALKS = {tuple((start + step*i) % 12 for i in range(12))
         for start in range(12) for step in (-1, 1)}
AXES = (1, 5, 9)
FIELDS = ("writer", "source", "walk", "closure_edge", "smiles", "readback")


def closure_edge(walk):
    a, b = walk[0], walk[-1]
    return a if (a + 1) % 12 == b else b


def writes():
    from rdkit import Chem, rdBase
    from check_triene_parity_query import candidate, indexed_word

    for source in PATTERNS:
        mol = candidate(source)
        seen = {}
        for _ in range(4096):
            text = Chem.MolToSmiles(mol, canonical=False, doRandom=True)
            walk = tuple(json.loads(mol.GetProp("_smilesAtomOutputOrder")))
            if walk not in WALKS:
                raise ValueError(f"Unexpected atom traversal: {walk}")
            if walk not in seen:
                parsed = Chem.MolFromSmiles(text)
                seen[walk] = (text, indexed_word(parsed, walk))
            if len(seen) == len(WALKS):
                break
        if seen.keys() != WALKS:
            raise RuntimeError(f"Missing traversals for {source}: {WALKS - seen.keys()}")
        for walk, (text, result) in sorted(seen.items()):
            yield (rdBase.rdkitVersion, source, ",".join(map(str, walk)),
                   closure_edge(walk), text, result)


def babel_word(text, walk):
    from openbabel import openbabel as ob

    reader = ob.OBConversion()
    assert reader.SetInFormat("smi")
    mol = ob.OBMol()
    assert reader.ReadString(mol, text) and mol.NumAtoms() == mol.NumBonds() == 12
    atoms = {original: mol.GetAtom(i) for i, original in enumerate(walk, 1)}
    facade = ob.OBStereoFacade(mol)
    letters = []
    for i in range(12):
        assert atoms[i].GetAtomicNum() == 6
        bond = mol.GetBond(atoms[i], atoms[(i+1) % 12])
        assert bond and bond.GetBondOrder() == (2 if i in AXES else 1)
        if i not in AXES:
            continue
        if not facade.HasCisTransStereo(bond.GetId()):
            letters.append("?")
            continue
        stereo = facade.GetCisTransStereo(bond.GetId())
        left, right = atoms[i-1].GetId(), atoms[i+2].GetId()
        if not stereo.GetConfig().specified:
            letters.append("?")
        else:
            same, opposite = stereo.IsCis(left, right), stereo.IsTrans(left, right)
            assert same != opposite
            letters.append("Z" if same else "E")
    return "".join(letters)


def verify(path, cross_read):
    with path.open(newline="") as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    versions = {row["writer"] for row in rows}
    assert len(versions) == 1
    version, = versions
    walks = set()
    outcomes = Counter()
    for row in rows:
        word, result = row["source"], row["readback"]
        walk = tuple(map(int, row["walk"].split(",")))
        assert walk in WALKS and word in PATTERNS and result in PATTERNS
        edge = closure_edge(walk)
        assert edge == int(row["closure_edge"])
        walks.add((word, walk))
        if cross_read:
            assert babel_word(row["smiles"], walk) == result, row
        if version in {"2025.09.6", "2026.09.3"}:
            expected = list(word)
            if version == "2025.09.6" and edge in AXES:
                i = AXES.index(edge)
                expected[i] = {"E": "Z", "Z": "E", "?": "?"}[word[i]]
            assert result == "".join(expected), row
        if version == "2025.09.6" and word != result:
            # On this triene the outgoing shoulder of the closing C=C is
            # unshared. Keep the full traversal and reverse only this mark.
            text = row["smiles"]
            assert text.startswith("C1") and text.endswith("C=1")
            opposite = {"/": "\\", "\\": "/"}
            corrected = text[:2] + opposite[text[2]] + text[3:]
            if cross_read:
                repaired = babel_word(corrected, walk)
            else:
                from rdkit import Chem
                from check_triene_parity_query import indexed_word
                repaired = indexed_word(Chem.MolFromSmiles(corrected), walk)
            assert repaired == word, row
        if word == result:
            outcomes["unchanged"] += 1
        elif "?" in word:
            outcomes["changed partial"] += 1
        elif "?" in result:
            outcomes["complete to partial"] += 1
        else:
            parities = ("even", "odd")
            before = parities[word.count("E") % 2]
            after = parities[result.count("E") % 2]
            outcomes[f"{before} to {after}"] += 1
    assert len(rows) == len(walks) == len(WALKS)*len(PATTERNS)
    print(f"RDKit {version}, {len(rows)} pattern/walk pairs: {dict(sorted(outcomes.items()))}")
    if cross_read:
        from openbabel import openbabel as ob
        print(f"Open Babel OBReleaseVersion {ob.OBReleaseVersion()} agrees on every indexed word.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", type=Path, help="write and verify the RDKit traversal table")
    mode.add_argument("--read", type=Path, help="check an existing table using Open Babel")
    args = parser.parse_args()
    if args.write:
        with TemporaryDirectory(dir=args.write.parent) as directory:
            table = Path(directory) / "walks.tsv"
            with table.open("w", newline="") as out:
                writer = csv.writer(out, delimiter="\t", lineterminator="\n")
                writer.writerow(FIELDS)
                writer.writerows(writes())
            verify(table, cross_read=False)
            table.replace(args.write)
    else:
        verify(args.read, cross_read=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation.")
    main()
