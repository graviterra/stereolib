"""Check endpoint-history label predictions on physically registered ring alkene frames.

Each oriented reversal changes how RDKit stores a double bond and its two
carrier references. The raw graphs retain their ring-side pairing. Separately
read SMILES and V3000 outputs, comparing both physical carriers and CIP codes.
"""
import argparse
import json
import sys
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'tools'))
from ring_return_witness import build, v3000_record


def inspect(mol, spec, marks, old_to_new):
    """Recover each ring-side pairing and predict stock CIP from reread bond orientation."""
    for b in mol.GetBonds():
        if b.HasProp('_CIPCode'):
            b.ClearProp('_CIPCode')
    rdCIPLabeler.AssignCIPLabels(mol)
    pairings, labels = [], []
    for (p, q), mark in zip(spec.axes, marks, strict=True):
        bond = mol.GetBondBetweenAtoms(old_to_new[p], old_to_new[q])
        assert bond.GetBondType() == Chem.BondType.DOUBLE and bond.IsInRing()
        stereo = bond.GetStereo()
        if stereo == Chem.BondStereo.STEREONONE or stereo == Chem.BondStereo.STEREOANY:
            assert not bond.HasProp('_CIPCode')
            pairings.append('?')
            labels.append('?')
            continue
        assert stereo in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS,
                          Chem.BondStereo.STEREOZ, Chem.BondStereo.STEREOE)
        refs = tuple(bond.GetStereoAtoms())
        assert len(refs) == 2
        forward = bond.GetBeginAtomIdx() == old_to_new[p]
        ring_sides = (old_to_new[(p-1) % spec.size], old_to_new[(q+1) % spec.size])
        if not forward:
            ring_sides = ring_sides[::-1]
        same_side = stereo in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ)
        trans = (not same_side) ^ (refs[0] != ring_sides[0]) ^ (refs[1] != ring_sides[1])
        entered_marked = (mark in 'RB') if forward else (mark in 'LB')
        label = bond.GetProp('_CIPCode')
        assert label == ('E' if trans ^ entered_marked else 'Z')
        pairings.append('T' if trans else 'C')
        labels.append(label)
    return ''.join(pairings), ''.join(labels)


def reflections(mol, spec):
    """Extend each end-exchanging ring reflection to every atom of a homogeneous all-cis graph."""
    ring = set(range(spec.size))
    def children(parent, center):
        return [a.GetIdx() for a in mol.GetAtomWithIdx(center).GetNeighbors()
                if a.GetIdx() != parent and a.GetIdx() not in ring]

    @cache
    def signature(parent, center):
        a = mol.GetAtomWithIdx(center)
        b = mol.GetBondBetweenAtoms(parent, center)
        return (a.GetAtomicNum(), a.GetTotalNumHs(), str(b.GetBondType()),
                tuple(sorted(signature(center, j) for j in children(parent, center))))

    for p, q in spec.axes:
        image = {i: (p+q-i) % spec.size for i in ring}
        assert image[p] == q and image[q] == p
        todo = [(i, image[i], -1, -1) for i in ring]
        while todo:
            u, v, pu, pv = todo.pop()
            x = sorted(children(pu, u), key=lambda j: (signature(u, j), j))
            y = sorted(children(pv, v), key=lambda j: (signature(v, j), j))
            assert len(x) == len(y)
            for a, b in zip(x, y, strict=True):
                assert signature(u, a) == signature(v, b) and a not in image
                image[a] = b
                todo.append((a, b, u, v))
        assert sorted(image.values()) == list(range(mol.GetNumAtoms()))
        assert all(image[image[i]] == i for i in image)
        for atom in mol.GetAtoms():
            other = mol.GetAtomWithIdx(image[atom.GetIdx()])
            assert (atom.GetAtomicNum(), atom.GetIsotope(), atom.GetFormalCharge(), atom.GetTotalNumHs(),
                    atom.GetChiralTag()) == (other.GetAtomicNum(), other.GetIsotope(), other.GetFormalCharge(),
                                              other.GetTotalNumHs(), other.GetChiralTag())
        for bond in mol.GetBonds():
            u, v = image[bond.GetBeginAtomIdx()], image[bond.GetEndAtomIdx()]
            other = mol.GetBondBetweenAtoms(u, v)
            assert other is not None and other.GetBondType() == bond.GetBondType()
            assert other.GetStereo() == bond.GetStereo()
            refs = tuple(image[j] for j in bond.GetStereoAtoms())
            assert tuple(other.GetStereoAtoms()) == (refs if other.GetBeginAtomIdx() == u else refs[::-1])


def check(marks, gaps, fixture):
    k = len(marks)
    n = None
    records = Counter()
    raw = 0
    for reverse in map(''.join, product('01', repeat=k)):
        for word in map(''.join, product('CT', repeat=k)):
            mol, spec = build(gaps, marks, pairing=word, reverse=reverse)
            n = mol.GetNumAtoms()
            registered = list(range(n))
            physical, label = inspect(mol, spec, marks, registered)
            assert physical == word
            assert label == ''.join(
                'E' if (ch == 'T') ^ (mark in ('LB' if bit == '1' else 'RB')) else 'Z'
                for ch, mark, bit in zip(word, marks, reverse, strict=True))
            raw += 1
            if marks == '0LRB' and gaps == (1,0,0,0):
                # Guard the CLI writer against both discarded ring stereo and
                # accidental assignments on pendant double bonds.
                checked = Chem.MolFromMolBlock(v3000_record(mol, spec, word))
                assert inspect(checked, spec, marks, registered) == (word, label)
            if word != 'C'*k:
                continue
            if marks == 'B'*k:
                reflections(mol, spec)
            # Read both formats for every all-cis mask. Order and references may
            # change in the writer. Report the extent of geometrical retention.
            smi = Chem.MolToSmiles(mol)
            new_to_old = json.loads(mol.GetProp('_smilesAtomOutputOrder'))
            assert sorted(new_to_old) == registered
            old_to_new = {old: new for new, old in enumerate(new_to_old)}
            block = Chem.MolToV3KMolBlock(mol)
            filename = None
            if k == 1 and reverse == '0':
                filename = 'cis-diheptylcyclooctene.sdf'
            if marks == '0LRB' and gaps == (1,1,1,1) and reverse in ('0000', '1111'):
                filename = f'heterogeneous-cis-{reverse}.sdf'
            if filename and fixture is not None:
                actual = block + '$$$$\n'
                if fixture[1]:
                    fixture[0].mkdir(parents=True, exist_ok=True)
                    (fixture[0] / filename).write_text(actual)
                block = (fixture[0] / filename).read_text().split('$$$$')[0]
            formats = [('SMILES', Chem.MolFromSmiles(smi), old_to_new),
                       ('V3000', Chem.MolFromMolBlock(block), registered)]
            if marks == '0LRB':
                rooted = Chem.MolToSmiles(mol, canonical=False, rootedAtAtom=spec.size-1)
                order = {old: new for new, old in enumerate(json.loads(mol.GetProp('_smilesAtomOutputOrder')))}
                formats.append(('rooted SMILES', Chem.MolFromSmiles(rooted), order))
            for fmt, dup, order in formats:
                assert dup is not None and dup.GetNumAtoms() == n
                assert dup.GetNumBonds() == mol.GetNumBonds()
                for old in registered:
                    a, b = mol.GetAtomWithIdx(old), dup.GetAtomWithIdx(order[old])
                    assert (a.GetAtomicNum(), a.GetTotalNumHs()) == (b.GetAtomicNum(), b.GetTotalNumHs())
                for bond in mol.GetBonds():
                    other = dup.GetBondBetweenAtoms(order[bond.GetBeginAtomIdx()], order[bond.GetEndAtomIdx()])
                    assert other is not None and other.GetBondType() == bond.GetBondType()
                configuration, codes = inspect(dup, spec, marks, order)
                records[fmt, 'preserved' if configuration == word else configuration] += 1
                if marks == 'B'*k:
                    assert configuration == word and codes == 'E'*k
                elif fmt == 'rooted SMILES':
                    assert configuration == word
                elif fmt == 'V3000' and gaps == (1,1,1,1):
                    assert configuration == word and codes == label
                elif gaps == (1,0,0,0):
                    if fmt == 'V3000':
                        assert configuration == 'CC?C'
                    elif rdBase.rdkitVersion in ('2025.09.6', '2026.09.3'):
                        assert configuration == ('TCCC' if rdBase.rdkitVersion == '2025.09.6' else 'CCCC')
    print(f'{marks}, gaps {gaps}, {rdMolDescriptors.CalcMolFormula(mol)}: {raw} masks/physical words; '
          f'all-cis readback {dict(sorted(records.items()))}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fixtures', type=Path, help='verify the saved one- and four-axis V3000 records')
    parser.add_argument('--write', action='store_true', help='regenerate the fixture before replaying')
    args = parser.parse_args()
    if args.write and not args.fixtures:
        parser.error('--write requires --fixtures')
    fixture = (args.fixtures, args.write) if args.fixtures else None
    print(f'RDKit {rdBase.rdkitVersion}', flush=True)
    for marks, gaps in [('B',(6,)), ('BB',(2,2)), ('BBB',(1,1,1)),
                        ('0LRB',(1,0,0,0)), ('0LRB',(1,1,1,1))]:
        check(marks, gaps, fixture)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to keep validation assertions enabled.")
    main()
