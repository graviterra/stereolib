"""Test return-dependent E/Z assignments on compact, localized hydrocarbon rings.

A ring segment is P=Q followed by a chosen number of methylenes. Each P has a
branched conjugated pendant whose atomic-number tree matches its backwards ring
arm up to the return. The all-cis geometric frames use the two ring neighbors.

For k axes and s[i] methylenes after Q[i], the ring length is r=2k+sum(s).
The reverse walk from P[i] encounters segment j=i-1, starting with s[j]
methylenes then Q[j]=P[j]. At that P both single-bond children continue
with the same reversed sequence. An arm leaving the ring early has fewer than
r remaining levels, so the defect in its own pendant cannot be reached.
Among the k-1 binary forks of the matched prefix, the constructed pendant
replaces exactly one terminal Q by a methyl. Its first differing child row
at sphere r is [1,1,1]; the fresh ring return gives [6,6,1] and the already
entered return gives the empty row. All other rows are unchanged up to
permutations of identical prefix branches. Summing the 2^d copies at level
d (0 <= d < k) across attachments gives k*(2^(k+1)-1) + 2^k*sum(s)
carbons including the ring. These are localized formal stereostructures;
the replay tests specified frames and does not infer a thermodynamic state.
"""
from functools import cache
from itertools import product

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors


def family(spacers, mask):
    k = len(spacers)
    r = 2*k + sum(spacers)
    mol = Chem.RWMol()
    axes = []
    for i in range(r):
        mol.AddAtom(Chem.Atom(6))
    p = 0
    for count, reverse in zip(spacers, mask, strict=True):
        axes.append(p)
        q = p + 1
        mol.AddBond(q if reverse else p, p if reverse else q, Chem.BondType.DOUBLE)
        for j in range(q, q+count+1):
            mol.AddBond(j, (j+1)%r, Chem.BondType.SINGLE)
        p = q+count+1

    @cache
    def arm(i, depth, modified):
        j = (i-1)%k
        first = 'C' * (spacers[j]+1)
        if depth == 1:
            return first if modified else first+'=C'
        return first+'=C('+arm(j, depth-1, modified)+')'+arm(j, depth-1, False)

    for i, p in enumerate(axes):
        attachment = mol.GetNumAtoms()
        mol.InsertMol(Chem.MolFromSmiles(arm(i, k, True)))
        mol.AddBond(p, attachment, Chem.BondType.SINGLE)
    Chem.SanitizeMol(mol)
    return mol.GetMol(), axes, r


def configure(template, axes, r, bits):
    mol = Chem.Mol(template)
    for p, bit in zip(axes, bits, strict=True):
        q = p+1
        bond = mol.GetBondBetweenAtoms(p,q)
        refs = ((p-1)%r,(q+1)%r)
        if bond.GetBeginAtomIdx() != p:
            refs = refs[::-1]
        bond.SetStereoAtoms(*refs)
        bond.SetStereo(Chem.BondStereo.STEREOTRANS if bit else Chem.BondStereo.STEREOCIS)
    Chem.SetDoubleBondNeighborDirections(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    return mol, ''.join(mol.GetBondBetweenAtoms(p,p+1).GetProp('_CIPCode') for p in axes)


def check_return(mol, axes, r):
    """Compare hydrogen-complete nuclear-charge trees with each rooting history."""
    # Intern a labelled rooted tree by its root atomic number and the multiset
    # of its children's tree identities. This preserves all parent groupings.
    identities = {}

    def node(element, children=()):
        key = (element, tuple(sorted(children)))
        return identities.setdefault(key, len(identities))

    hydrogen = node(1)
    carbon_copy = node(6)

    def tree(path, depth, *, repair, returned, duplicate=False):
        if depth == 0:
            return carbon_copy
        if repair and path == returned:
            return node(6, [hydrogen]*3)
        if duplicate:
            return carbon_copy
        a = mol.GetAtomWithIdx(path[-1])
        children = [hydrogen]*a.GetTotalNumHs()
        for bond in a.GetBonds():
            j = bond.GetOtherAtomIdx(path[-1])
            if j != path[-2]:
                children.append(tree((*path, j), depth-1, repair=repair,
                                     returned=returned, duplicate=j in path))
            if bond.GetBondType() == Chem.BondType.DOUBLE:
                children.append(carbon_copy)
        return node(6, children)

    for p in axes:
        q = p+1
        pendant, = [a.GetIdx() for a in mol.GetAtomWithIdx(p).GetNeighbors() if a.GetIdx() >= r]
        backward = tuple((p-i)%r for i in range(1, r))
        assert backward[-1] == q
        for prefix in ((p,), (q,p)):
            ring = (*prefix, backward[0])
            arm = (*prefix, pendant)
            target = (*prefix, *backward)
            for depth in (r-2, r-1):
                actual = tree(ring, depth, repair=False, returned=target)
                exterior = tree(arm, depth, repair=False, returned=target)
                assert (actual == exterior) == (depth == r-2)
                assert tree(ring, depth, repair=True, returned=target) == exterior
            # On fresh arrival at Q the backward ring step and pi copy of
            # P are carbon and Q bears H. Entered Q is a terminal duplicate.
            assert mol.GetAtomWithIdx(q).GetTotalNumHs() == 1
            assert mol.GetBondBetweenAtoms(q, p).GetBondType() == Chem.BondType.DOUBLE
            assert (q in target[:-1]) == (prefix == (q,p))


def physical_frames(mol):
    """Decode same-side ring carriers, independently of a chosen RDKit stereo reference."""
    frames = []
    for bond in mol.GetBonds():
        if bond.GetBondType() != Chem.BondType.DOUBLE or not bond.IsInRing():
            continue
        refs = list(bond.GetStereoAtoms())
        assert len(refs) == 2
        cis = bond.GetStereo() in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ)
        assert cis or bond.GetStereo() in (Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)
        ring_sides = [mol.GetBondBetweenAtoms(end, ref).IsInRing() for end, ref in
                      zip((bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()), refs, strict=True)]
        frames.append(cis == (ring_sides[0] == ring_sides[1]))
    return frames


def check(spacers, exhaustive):
    k = len(spacers)
    zero = (0,)*k
    template, axes, r = family(spacers, zero)
    assert r >= 8
    assert not any(a.GetIsAromatic() for a in template.GetAtoms())
    assert len(template.GetRingInfo().AtomRings()) == 1
    assert set(template.GetRingInfo().AtomRings()[0]) == set(range(r))
    assert template.GetNumAtoms() == k*(2**(k+1)-1) + sum(spacers)*2**k
    perceived = {s.centeredOn for s in Chem.FindPotentialStereo(template)
                 if s.type == Chem.StereoType.Bond_Double and template.GetBondWithIdx(s.centeredOn).IsInRing()}
    assert perceived == {template.GetBondBetweenAtoms(p,p+1).GetIdx() for p in axes}
    check_return(template, axes, r)
    masks = (list(product((0, 1), repeat=k)) if exhaustive else
             [zero, (1,)*k, tuple(i%2 for i in range(k))])
    identity = None
    for mask in masks:
        template, _, _ = family(spacers, mask)
        mol, letters = configure(template, axes, r, zero)
        assert letters == ''.join('E' if bit else 'Z' for bit in mask)
        assert physical_frames(mol) == [True]*k
        # The same ordinary SMILES rereads to the same physical ring-cis
        # configuration even when reference atoms in the string change.
        smi = Chem.MolToSmiles(mol, canonical=False, rootedAtAtom=r-1)
        if identity is None:
            identity = smi
            assert physical_frames(Chem.MolFromSmiles(smi)) == [True]*k
        assert smi == identity
    print(f"{rdMolDescriptors.CalcMolFormula(template)}, spacers={spacers}: {k} ring-cis "
          f"frames; all prefixes tie through sphere {r-1}, split at {r}; "
          f"{len(masks)} direction masks verified.", flush=True)


def main():
    print(f"RDKit {rdBase.rdkitVersion}")
    # Odd all-conjugated 10- and 14-membered rings become aromatic in
    # these releases. One methylene breaks that conjugated cycle.
    for k in (5,7):
        m, _, r = family((0,)*k, (0,)*k)
        assert {a.GetIdx() for a in m.GetAtoms() if a.GetIsAromatic()} == set(range(r))
    # An unbroken six-membered triene is aromatic, and seven-membered
    # rings fall below the toolkit ring-size threshold for ordinary E/Z.
    m, ax, r = family((0,0,1), (0,0,0))
    assert r == 7 and not any(s.type == Chem.StereoType.Bond_Double and m.GetBondWithIdx(s.centeredOn).IsInRing()
                              for s in Chem.FindPotentialStereo(m))
    for spacers, exhaustive in (
        ((0,0,2), True), ((0,1,1), True), ((1,1,1), True), ((0,)*4, True),
        ((0,0,0,0,1), True), ((0,)*6, True), ((0,)*6+(1,), False), ((0,)*8, False),
    ):
        check(spacers, exhaustive)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled.")
    main()
