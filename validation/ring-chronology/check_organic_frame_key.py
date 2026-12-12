"""Replay framed-graph keys and ordinary SMILES on public glycans and synthetic epimers."""

import gzip
import json
import sys
from pathlib import Path
from time import perf_counter

from rdkit import Chem, rdBase

from check_glucopyranose_tree_cip import network_molecule

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from stereo_frame_key import molecular_key
from stereo_frame_smiles import representative_from_key

DATA = ROOT / "docs/papers/data"
CIDS = (170484, 16216990, 123914, 643987, 440993, 121853, 16219579, 168012)


def checked(text):
    key = molecular_key(text)
    smiles = representative_from_key(key)
    assert molecular_key(smiles) == key
    return key, smiles


def public_glycans():
    panel = DATA / "glycan-public-panel"
    outputs = (panel / "opsin-2.10.0.smi").read_text().splitlines()
    counts = []
    for i, (cid, output) in enumerate(zip(CIDS, outputs, strict=True), start=1):
        ref, = json.loads((panel / f"{i}.json").read_text())["PropertyTable"]["Properties"]
        assert ref["CID"] == cid
        key, rep = checked(ref["SMILES"])
        assert (key, rep) == checked(output)
        th = sum(f[0] == "TH" for f in json.loads(key)[3])
        assert th == ref["DefinedAtomStereoCount"]
        counts.append(th)
    print("Eight pinned PubChem / OPSIN 2.10.0 pairs identical in full key and representative;",
          "specified TH counts in panel order", counts)


def held_out():
    folder = DATA / "glucan-ring-motion"
    prefix = "pubchem-monoglucosyl-71297292"
    row, = json.loads((folder / (prefix + ".json")).read_text())["PropertyTable"]["Properties"]
    assert row["CID"] == 71297292
    key, rep = checked(row["SMILES"])
    assert len(json.loads(key)[3]) == row["DefinedAtomStereoCount"] == 59
    raw_key, raw_rep = checked((folder / (prefix + ".opsin.smi")).read_text().strip())
    assert raw_key != key and raw_rep != rep
    with gzip.open(folder / (prefix + "-single-swaps.smi.gz"), "rt") as f:
        variants = f.read().splitlines()
    assert len(variants) == 59
    alternatives = [checked(s) for s in variants]
    assert len({k for k, _ in alternatives}) == len({r for _, r in alternatives}) == 59
    assert all(k != raw_key and r != raw_rep for k, r in alternatives)
    assert [i for i, (k, _) in enumerate(alternatives) if k == key] == [39]
    assert [i for i, (_, r) in enumerate(alternatives) if r == rep] == [39]
    print("CID 71297292: unchanged OPSIN differs; all 59 one-swap outputs distinct, "
          "index 39 alone reproduces the reference key and the same ordinary SMILES.")


def reverse_text(mol):
    permuted = Chem.RenumberAtoms(mol, list(reversed(range(mol.GetNumAtoms()))))
    return Chem.MolToSmiles(permuted, canonical=False, isomericSmiles=True)


def large(layout):
    n = 127
    edges = ([(i, i-1, 4) for i in range(1, n)] if layout == "linear" else
             [(i, (i-1)//2, 4 if i % 2 else 6) for i in range(1, n)])
    start = perf_counter()
    records = []
    for flips in ((), ((n-1, 2),)):
        mol, _ = network_molecule(n, edges, flips, ())
        text = Chem.MolToSmiles(mol, canonical=False, isomericSmiles=True)
        alternate = reverse_text(mol)
        assert text != alternate
        key, rep = checked(text)
        assert checked(alternate) == (key, rep)
        frames = json.loads(key)[3]
        assert len(frames) == 635 and all(f[0] == "TH" for f in frames)
        records.append((key, rep))
    assert all(a != b for a, b in zip(*records, strict=True))
    print(f"127-residue {layout}, {mol.GetNumHeavyAtoms()} heavy atoms, 635 TH frames: "
          f"two traversals agree for parent and terminal residue 126/C2 epimer; epimers "
          f"differ in key and SMILES. {perf_counter()-start:.3f} s")
    return records[0][0]


def chemistry_controls():
    # Swap the carrier on one end and compensate by reversing the directional
    # bond; deleting that compensation produces the other configuration.
    triples = (
        ("F[C@H](Cl)Br", "[H][C@@](F)(Cl)Br", "[H][C@](F)(Cl)Br"),
        ("F/C(Cl)=C(/Br)I", r"Cl/C(F)=C(\Br)I", "Cl/C(F)=C(/Br)I"),
        ("C/C(F)=N/O", r"F/C(C)=N\O", "F/C(C)=N/O"),
        ("[13cH]1ccccc1", "[13CH]1=CC=CC=C1", "c1ccccc1"),
    )
    for src, alt, different in triples:
        key, rep = checked(src)
        assert checked(alt) == (key, rep)
        k2, r2 = checked(different)
        assert k2 != key and r2 != rep
    mixed = "F[C@H](Cl)C[NH2]->[Co@OH1+3](<-[NH3])(<-[OH2])(<-[Br-])(<-[Cl-])<-[F-]"
    states = []
    for th in ("@", "@@"):
        for oh in ("OH1", "OH2"):
            s = mixed.replace("[C@H]", f"[C{th}H]").replace("OH1", oh)
            key, rep = checked(s)
            assert checked(reverse_text(Chem.MolFromSmiles(s))) == (key, rep)
            assert sorted(frame[0] for frame in json.loads(key)[3]) == ["OH", "TH"]
            states.append((key, rep))
    assert len({k for k, _ in states}) == len({r for _, r in states}) == 4
    print("Explicit H parity, changed alkene and imine reference carriers, aromatic/Kekule "
          "isotope controls, and four independently varied mixed TH/OH frames pass.")


def octyl_ring_closure():
    # Moving only the double-order token across the paired ring digits
    # reverses an RDKit bond record, while leaving its geometry intact.
    states = []
    for direction in (chr(92), "/"):
        forms = [f"CCCCCCCC/C=1CCCCCC{direction}C1", f"CCCCCCCC/C1CCCCCC{direction}C=1"]
        first, second = map(checked, forms)
        assert first == second
        states.append(first)
    assert states[0][0] != states[1][0] and states[0][1] != states[1][1]
    assert checked("[F:3][C@H:7]([Cl:12])[Br:9]") == checked("F[C@H](Cl)Br")
    print("Octylcyclooctene: equivalent ring digit placements agree for each geometry; the two geometries differ.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to retain the verification assertions.")
    print("RDKit", rdBase.rdkitVersion, flush=True)
    public_glycans()
    held_out()
    chemistry_controls()
    octyl_ring_closure()
    assert large("linear") != large("binary 4/6-branched")
