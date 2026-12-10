"""Certify exchanges of two explicit-H acyclic substituents on an alkene end."""

from rdkit import Chem

_SINGLE = Chem.BondType.SINGLE
_DOUBLE = Chem.BondType.DOUBLE
_ST = Chem.BondStereo
_CIS = (_ST.STEREOCIS, _ST.STEREOZ)
_CONFIGURED = (*_CIS, _ST.STEREOTRANS, _ST.STEREOE)
_VALENCE = {1: 1, 6: 4, 8: 2, 9: 1, 17: 1, 35: 1, 53: 1}


def _tree(mol, end, root, forbidden, classes):
    """Orient a detached tree and compute shared bottom-up constitutional classes."""
    parent = {root: end}
    nodes = [root]
    children = {}
    for i in nodes:
        atom = mol.GetAtomWithIdx(i)
        z = atom.GetAtomicNum()
        if (
            i in forbidden
            or z not in _VALENCE
            or atom.GetIsAromatic()
            or atom.HasQuery()
            or atom.GetFormalCharge()
            or atom.GetNumRadicalElectrons()
            or atom.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED
            or atom.GetNumImplicitHs()
            or atom.GetNumExplicitHs()
        ):
            return None
        kids = []
        valence = 0
        doubles = 0
        terminals = set()
        has_twins = False
        for bond in atom.GetBonds():
            kind = bond.GetBondType()
            if (
                bond.HasQuery()
                or bond.GetIsAromatic()
                or kind not in (_SINGLE, _DOUBLE)
                or (kind == _SINGLE and bond.GetStereo() != _ST.STEREONONE)
            ):
                return None
            valence += 1 + (kind == _DOUBLE)
            doubles += kind == _DOUBLE
            other = bond.GetOtherAtom(atom)
            j = other.GetIdx()
            if other.GetDegree() == 1:
                identity = (other.GetAtomicNum(), other.GetIsotope())
                has_twins |= identity in terminals
                terminals.add(identity)
            if j == parent[i]:
                continue
            if j == end or j in parent:
                return None
            parent[j] = i
            kids.append((j, int(kind)))
            nodes.append(j)
        if valence != _VALENCE[z] or doubles > 1 or (doubles and z != 6):
            return None
        # A pair of identical terminal neighbours rules out tetrahedral
        # stereogenicity regardless of the rest of the molecular graph.
        if z == 6 and not doubles and not has_twins:
            return None
        children[i] = kids
    ranks = {}
    for i in reversed(nodes):
        atom = mol.GetAtomWithIdx(i)
        children[i].sort(key=lambda pair: (pair[1], ranks[pair[0]]))
        key = (
            atom.GetAtomicNum(),
            atom.GetIsotope(),
            tuple((order, ranks[j]) for j, order in children[i]),
        )
        ranks[i] = classes.setdefault(key, len(classes))
    return ranks[root], children


def _frame(mol, u, v):
    bond = mol.GetBondBetweenAtoms(u, v)
    if bond.GetStereo() not in _CONFIGURED:
        return None
    refs = tuple(bond.GetStereoAtoms())
    if bond.GetBeginAtomIdx() != u:
        refs = refs[::-1]
    if len(refs) != 2 or any(
        r == opposite or mol.GetBondBetweenAtoms(at, r) is None
        for at, opposite, r in ((u, v, refs[0]), (v, u, refs[1]))
    ):
        return None
    return refs, bond.GetStereo() in _CIS


def interchangeable_pendants(mol, end, arms, protected):
    """Prove an exchange fixing the protected focus, on an explicit-H graph.

    The supplied end must have one double bond and two single bonds to the
    candidate arms. A negative result means no exchange was certified.
    """
    if len(arms) != 2 or arms[0] == arms[1] or not 0 <= end < mol.GetNumAtoms():
        return False
    center = mol.GetAtomWithIdx(end)
    if center.GetAtomicNum() != 6 or center.GetDegree() != 3:
        return False
    singles = {
        b.GetOtherAtomIdx(end) for b in center.GetBonds() if b.GetBondType() == _SINGLE
    }
    partners = [
        b.GetOtherAtomIdx(end) for b in center.GetBonds() if b.GetBondType() == _DOUBLE
    ]
    if set(arms) != singles or len(partners) != 1:
        return False
    forbidden = set(protected) | set(partners)
    classes = {}
    left = _tree(mol, end, arms[0], forbidden, classes)
    if left is None:
        return False
    right = _tree(mol, end, arms[1], forbidden, classes)
    if right is None or left[0] != right[0]:
        return False
    lkids, rkids = left[1], right[1]
    if not lkids.keys().isdisjoint(rkids):
        return False
    mapping = {end: end}
    pairs = [tuple(arms)]
    double_edges = []
    for i, j in pairs:
        mapping[i] = j
        for (u, order), (v, _) in zip(lkids[i], rkids[j], strict=True):
            pairs.append((u, v))
            if order == int(_DOUBLE):
                double_edges.append((i, u))
    for a, b in double_edges:
        old = _frame(mol, a, b)
        new = _frame(mol, mapping[a], mapping[b])
        if old is None or new is None:
            return False
        refs, together = old
        others, same_side = new
        switched = (mapping[refs[0]] != others[0]) ^ (mapping[refs[1]] != others[1])
        if together ^ same_side ^ switched:
            return False
    return True
