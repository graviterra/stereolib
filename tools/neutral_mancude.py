"""Effective bond-duplicate atomic numbers in neutral, closed-shell Centres 1.0.

This implements the neutral H/C/N/O cases of Mancude.CalcFracAtomNums and
Node.newTerminalChild at aaed608ee1d917fcd5f72964d9ca6227bd790804.
Neutral monovalent halogens may also be present. Atom indices are preserved.
For aromatic input we compare the explicit Kekulé connection table chosen by
RDKit. Charges, query structures and variable connectivity are outside this model.
"""
from collections import deque
from fractions import Fraction

from rdkit import Chem


VALENCE = {1: 1, 6: 4, 7: 3, 8: 2, 9: 1, 17: 1, 35: 1, 53: 1}


def _localized(mol):
    if mol is None or mol.HasProp("_molLinkNodes") or any(
            bond.HasQuery() or bond.HasProp("_MolFileBondEndPts") for bond in mol.GetBonds()
    ) or any(group.GetProp("TYPE") in {"SRU", "MON", "COP", "CRO", "MOD", "MER", "ANY"}
             for group in Chem.GetMolSubstanceGroups(mol)):
        raise ValueError("Expected an enumerated molecular connection table")
    m = Chem.Mol(mol)
    # Preserve an explicitly supplied Kekulé matching, even if RDKit would
    # otherwise perceive its bonds as aromatic before localizing them again.
    Chem.SanitizeMol(m, sanitizeOps=(Chem.SanitizeFlags.SANITIZE_ALL
                                    ^ Chem.SanitizeFlags.SANITIZE_SETAROMATICITY))
    Chem.Kekulize(m, clearAromaticFlags=True)
    for atom in m.GetAtoms():
        if (atom.HasQuery() or atom.GetFormalCharge() or atom.GetNumRadicalElectrons()
                or atom.GetTotalValence() != VALENCE.get(atom.GetAtomicNum())):
            raise ValueError("Expected neutral closed-shell H/C/N/O or monovalent halogens")
    if any(b.GetBondType() not in (Chem.BondType.SINGLE, Chem.BondType.DOUBLE,
                                   Chem.BondType.TRIPLE) for b in m.GetBonds()):
        raise ValueError("Expected localized single, double or triple bonds")
    return m


def _fractions(mol, *, disjoint_seed=False):
    atoms = list(mol.GetAtoms())
    numbers = [atom.GetAtomicNum() for atom in atoms]
    fractions = [(z, 1) for z in numbers]
    # At the validated valences these degree conditions force exactly one
    # double bond and otherwise singles, including implicit or explicit H.
    # Thus even the seed field is independent of which edge carries the double.
    active = {atom.GetIdx() for atom in atoms
              if atom.IsInRing() and (atom.GetAtomicNum(), atom.GetTotalDegree())
              in ((6, 3), (7, 2))}
    # The release skips its entire averaging pass unless a seed nitrogen exists.
    if not disjoint_seed and not any(numbers[i] == 7 for i in active):
        return fractions

    adjacent = [[n.GetIdx() for n in a.GetNeighbors()] for a in atoms]
    counts = [sum(n in active for n in row) for row in adjacent]
    queue = deque(i for i in active if counts[i] == 1)
    while queue:
        i = queue.popleft()
        active.remove(i)
        for j in adjacent[i]:
            counts[j] -= 1
            if j in active and counts[j] == 1:
                queue.append(j)

    # Relaxation counts ALL edges. The subsequent connected components use
    # only ring edges. A surviving singleton consequently has raw value 0/0.
    while active:
        seed = active.pop()
        part = {seed}
        queue.append(seed)
        while queue:
            i = queue.popleft()
            for bond in atoms[i].GetBonds():
                j = bond.GetOtherAtomIdx(i)
                if j in active and bond.IsInRing():
                    active.remove(j)
                    part.add(j)
                    queue.append(j)
        for i in part:
            members = [j for j in adjacent[i] if j in part]
            fractions[i] = (sum(numbers[j] for j in members), len(members))
    return fractions


def atom_fractions(mol):
    """Return unreduced (numerator, denominator) pairs from stock preprocessing."""
    return tuple(_fractions(_localized(mol)))


def effective_copy_labels(mol):
    """Return each atom's multiset of effective multiple-bond copy labels.

    A single-bond port reader may use these at every nonroot real occurrence.
    The digraph suppresses outgoing copies at a fresh root. Ordinary ring
    returns always keep the actual element of their target.
    """
    m = _localized(mol)
    fractions = _fractions(m)
    rows = []
    for atom, (num, den) in zip(m.GetAtoms(), fractions, strict=True):
        copies = []
        for bond in atom.GetBonds():
            extra = int(bond.GetBondTypeAsDouble()) - 1
            if extra:
                z = bond.GetOtherAtom(atom).GetAtomicNum()
                label = Fraction(num, den) if den > 1 else Fraction(z)
                copies.extend([label] * extra)
        rows.append(tuple(sorted(copies)))
    return tuple(rows)


def spectator_sensitive_copies(mol):
    """Directed (emitter, target) bonds relabelled by adding a disjoint nitrogen seed.

    On a previously seedless input, the newly averaged parts contain only C.
    At susceptible ring carbons the stored mean is 12/2. Their two in-part
    neighbours are carbon and their third bond is a double bond to O or N.
    """
    m = _localized(mol)
    before = _fractions(m)
    after = _fractions(m, disjoint_seed=True)
    result = []
    for atom, old, new in zip(m.GetAtoms(), before, after, strict=True):
        if old == new or new[1] <= 1:
            continue
        for bond in atom.GetBonds():
            other = bond.GetOtherAtom(atom)
            if bond.GetBondType() == Chem.BondType.DOUBLE and other.GetAtomicNum() in (7, 8):
                result.append((atom.GetIdx(), other.GetIdx()))
    return tuple(sorted(result))
