"""Test independent C=C record reversals on connected, end-marked polyamines.

Run with RDKit 2025.09.6. Each physical bit specifies cis (0) or trans (1)
between the two exterior ring neighbours, independent of the atom chosen to
start the double bond. A mask bit of one starts the record at the CH end q.
The panel tests assigned stereo graphs; it makes no conformational-accessibility
claim about a trans-cyclooctene. Site order follows the backbone from F to Cl.
"""

import argparse
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

SINGLE, DOUBLE = Chem.BondType.SINGLE, Chem.BondType.DOUBLE
CIS, TRANS = Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS


def scaffold(mask):
    mol = Chem.RWMol()

    def attach(previous, symbol):
        new = mol.AddAtom(Chem.Atom(symbol))
        mol.AddBond(previous, new, SINGLE)
        return new

    tail = attach(mol.AddAtom(Chem.Atom("F")), "C")
    axes = []
    for reverse in mask:
        nitrogen = attach(tail, "N")
        tether = nitrogen
        for _ in range(8):
            tether = attach(tether, "C")
        p = attach(tether, "C")
        q = mol.AddAtom(Chem.Atom("C"))
        mol.AddBond(q if reverse else p, p if reverse else q, DOUBLE)
        r = attach(q, "C")
        l = r
        for _ in range(5):
            l = attach(l, "C")
        mol.AddBond(l, p, SINGLE)
        axes.append((p, q, l, r))
        tail = attach(attach(nitrogen, "C"), "C")
    attach(tail, "Cl")
    Chem.SanitizeMol(mol)
    assert len(Chem.GetMolFrags(mol)) == 1
    for p, q, _, _ in axes:
        assert mol.GetAtomWithIdx(p).GetTotalNumHs() == 0 and mol.GetAtomWithIdx(q).GetTotalNumHs() == 1
        assert mol.GetBondBetweenAtoms(p, q).IsInRingSize(8)
    return mol.GetMol(), axes


def annotated(template, axes, word, mask):
    mol = Chem.Mol(template)
    for (p, q, l, r), trans, reverse in zip(axes, word, mask, strict=True):
        b = mol.GetBondBetweenAtoms(p, q)
        assert (b.GetBeginAtomIdx(), b.GetEndAtomIdx()) == ((q, p) if reverse else (p, q))
        b.SetStereoAtoms(*((r, l) if reverse else (l, r)))
        b.SetStereo(TRANS if trans else CIS)
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol


def labels(mol, axes):
    for b in mol.GetBonds():
        if b.HasProp("_CIPCode"):
            b.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    return "".join(mol.GetBondBetweenAtoms(p, q).GetProp("_CIPCode") for p, q, _, _ in axes)


def identity(mol):
    return Chem.MolToSmiles(mol, isomericSmiles=True), Chem.MolToInchi(mol)


def smiles(word, mask):
    """Move only the '=' between matching ring digits; keep the directional marks."""
    branches = []
    for trans, reverse in zip(word, mask, strict=True):
        first, last = ("1", "=1") if reverse else ("=1", "1")
        mark = "/" if trans else "\\"
        branches.append("N(CCCCCCCC/C" + first + "CCCCCC" + mark + "C" + last + ")CC")
    return "FC" + "".join(branches) + "Cl"


def parsed_axes(mol):
    # Read the indexed word back in the F-to-Cl direction, independently of
    # text branch order or which atom RDKit stored first in each bond.
    source, = [a.GetIdx() for a in mol.GetAtoms() if a.GetSymbol() == "F"]
    sink, = [a.GetIdx() for a in mol.GetAtoms() if a.GetSymbol() == "Cl"]
    nitrogens = [i for i in Chem.GetShortestPath(mol, source, sink)
                 if mol.GetAtomWithIdx(i).GetSymbol() == "N"]
    distance = Chem.GetDistanceMatrix(mol)
    indexed = {}
    for bond in mol.GetBonds():
        if bond.GetBondType() != DOUBLE:
            continue
        p, q = sorted((bond.GetBeginAtom(), bond.GetEndAtom()), key=lambda a: a.GetTotalNumHs())
        assert (p.GetTotalNumHs(), q.GetTotalNumHs()) == (0, 1)
        pi, qi = p.GetIdx(), q.GetIdx()
        l, = [a.GetIdx() for a in p.GetNeighbors() if a.IsInRing() and a.GetIdx() != qi]
        r, = [a.GetIdx() for a in q.GetNeighbors() if a.GetIdx() != pi]
        nitrogen, = [i for i in nitrogens if distance[i, pi] == 9]
        assert nitrogen not in indexed and bond.IsInRingSize(8)
        indexed[nitrogen] = (pi, qi, l, r)
    return [indexed[i] for i in nitrogens]


def read_pairing(mol, axes):
    bits, mask = [], []
    for p, q, left, right in axes:
        b = mol.GetBondBetweenAtoms(p, q)
        reverse = b.GetBeginAtomIdx() == q
        refs = (right, left) if reverse else (left, right)
        assert tuple(b.GetStereoAtoms()) == refs
        tag = b.GetStereo()
        assert tag in (CIS, TRANS, Chem.BondStereo.STEREOZ, Chem.BondStereo.STEREOE)
        bits.append(int(tag in (TRANS, Chem.BondStereo.STEREOE)))
        mask.append(int(reverse))
    return tuple(bits), tuple(mask)


def expected(word, mask):
    return "".join("E" if t ^ reverse else "Z" for t, reverse in zip(word, mask, strict=True))


def check_panel(k, witness):
    choices = list(product((0, 1), repeat=k))
    identities = {}
    images = {word: set() for word in choices}
    wire_axes = None
    for mask in choices:
        template, axes = scaffold(mask)
        for word in choices:
            mol = annotated(template, axes, word, mask)
            text = smiles(word, mask)
            assert text.replace("=", "") == smiles(word, (0,)*k).replace("=", "")
            if k == 2 and word == (0, 0) and witness:
                witness.write(text + " mask_" + "".join(map(str, mask)) + "\n")
            wire = Chem.MolFromSmiles(text)
            assert wire is not None
            if wire_axes is None:
                wire_axes = parsed_axes(wire)
                assert len(wire_axes) == k
            assert read_pairing(wire, wire_axes) == (word, mask)
            assert read_pairing(mol, axes) == (word, mask)
            ids = identity(wire)
            assert ids == identity(mol)
            assert all(ids) and ids == identities.setdefault(word, ids), (word, mask)
            result = labels(wire, wire_axes)
            assert result == labels(mol, axes)
            assert result == expected(word, mask), (word, mask, result)
            images[word].add(result)
    assert all(len(v) == len(choices) for v in images.values())
    assert all(len({ids[i] for ids in identities.values()}) == len(choices) for i in (0, 1))
    print(f"k={k}: {len(choices)} physical words × {len(choices)} order masks, "
          f"{len(identities)} distinct SMILES and InChI identities; SMILES and API label XOR verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    if rdBase.rdkitVersion != "2025.09.6":
        raise SystemExit(f"This release-specific regression requires RDKit 2025.09.6, found {rdBase.rdkitVersion}")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", type=Path, help="write four all-ring-cis two-ring SMILES records")
    args = parser.parse_args()
    print(f"RDKit {rdBase.rdkitVersion}. Physical 0 = ring cis, mask 0 = p first, label 0 = Z.")
    for size in range(1, 7):
        if size == 2 and args.witness:
            with args.witness.open("w", encoding="ascii") as witness:
                check_panel(size, witness)
            supplier = Chem.SmilesMolSupplier(str(args.witness), titleLine=False)
            records = [supplier[i] for i in range(len(supplier))]
            assert len(records) == 4
            keys = set()
            readings = []
            for record, mask in zip(records, product((0, 1), repeat=2), strict=True):
                assert record is not None
                axes = parsed_axes(record)
                assert read_pairing(record, axes) == ((0, 0), mask)
                readings.append(labels(record, axes))
                keys.add(Chem.MolToInchiKey(record))
            assert len(keys) == 1 and readings == ["ZZ", "ZE", "EZ", "EE"]
            print(f"Two-ring cis/cis .smi file: {' '.join(readings)}; one InChIKey {keys.pop()}.")
        else:
            check_panel(size, None)
