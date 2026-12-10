"""Recover specified tetrahedral hands from strictly ranked occurrences of a rooted tree.

Supports ordinary neutral saturated H/C/O/F/Cl/Br/I trees and monocycles.
On a monocycle choose a carbon root on the unique ring. A walk returning to
that root ends at a duplicate carbon with three phantom children. Rerooting
uses this one expansion throughout. Occurrence letters need not be the final
descriptors at those physical atoms in the original molecule.

Only explicitly tagged carbons are variables. No inference of unmarked
stereochemistry, ring conformations or polycyclic CIP assignments is made.
"""

from collections.abc import Mapping
from dataclasses import dataclass
from itertools import combinations

from rdkit import Chem
from unicyclic_constitutional_priority import _combine

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
UNSPEC = Chem.ChiralType.CHI_UNSPECIFIED
VALENCE = {1: 1, 6: 4, 8: 2, 9: 1, 17: 1, 35: 1, 53: 1}


@dataclass(frozen=True)
class Witness:
    atom: int
    walk: tuple[int, ...]
    frame: tuple[int, ...]
    decreasing_priority: tuple[int, ...]

    @property
    def odd(self) -> bool:
        order = tuple(self.frame.index(j) for j in self.decreasing_priority)
        return bool(sum(a > b for a, b in combinations(order, 2)) % 2)


@dataclass(frozen=True)
class Certificate:
    """One witness per tagged carbon in increasing physical atom index."""

    root: int
    witnesses: tuple[Witness, ...]

    @property
    def centers(self) -> tuple[int, ...]:
        return tuple(w.atom for w in self.witnesses)

    @property
    def roots(self) -> tuple[int, ...]:
        """The primary root and any second root actually used for a witness."""
        return tuple(dict.fromkeys((self.root, *(w.walk[0] for w in self.witnesses))))

    def encode_hands(self, hands: Mapping[int, bool]) -> str:
        if set(hands) != set(self.centers) or any(
            type(x) is not bool for x in hands.values()
        ):
            raise ValueError(
                "Expected exactly the tagged atom indices and Boolean CW parities"
            )
        return "".join("R" if hands[w.atom] ^ w.odd else "S" for w in self.witnesses)

    def decode(self, letters: str) -> dict[int, bool]:
        """Recover the RDKit neighbour-frame CW flag for every tagged atom."""
        if (
            not isinstance(letters, str)
            or len(letters) != len(self.witnesses)
            or set(letters) - {"R", "S"}
        ):
            raise ValueError("Expected one uppercase R or S per recorded witness")
        return {
            w.atom: (v == "R") ^ w.odd
            for w, v in zip(self.witnesses, letters, strict=True)
        }


def _prepare(mol, root):
    if mol is None:
        raise ValueError("Expected a molecule")
    m = Chem.Mol(mol)
    if type(root) is not int or not 0 <= root < m.GetNumAtoms():
        raise ValueError("Expected an in-range physical root")
    if len(Chem.GetMolFrags(m)) != 1:
        raise ValueError("Expected one connected molecule")
    if any(
        g.GetGroupType() != Chem.StereoGroupType.STEREO_ABSOLUTE
        for g in m.GetStereoGroups()
    ):
        raise ValueError("Only absolute tetrahedral stereochemistry is supported")
    if any(
        b.HasQuery()
        or b.GetBondType() != Chem.BondType.SINGLE
        or b.GetIsAromatic()
        or b.GetStereo() != Chem.BondStereo.STEREONONE
        for b in m.GetBonds()
    ):
        raise ValueError("Expected ordinary single bonds without bond stereo")
    if any(
        a.HasQuery()
        or a.GetIsotope()
        or a.GetFormalCharge()
        or a.GetIsAromatic()
        or a.GetAtomicNum() not in VALENCE
        or a.GetChiralTag() not in (CW, CCW, UNSPEC)
        or (a.GetChiralTag() != UNSPEC and a.GetAtomicNum() != 6)
        for a in m.GetAtoms()
    ):
        raise ValueError(
            "Expected supported unlabelled atoms with carbon tetrahedral tags only"
        )
    Chem.SanitizeMol(m)
    rings = m.GetRingInfo().AtomRings()
    if len(rings) > 1:
        raise ValueError("Polycyclic CIP expansions are outside this reader")
    if rings and (root not in rings[0] or m.GetAtomWithIdx(root).GetAtomicNum() != 6):
        raise ValueError("On a monocycle the root must be a carbon on its unique ring")
    expanded = Chem.AddHs(m)
    if any(
        a.GetDegree() != VALENCE[a.GetAtomicNum()] or a.GetNumRadicalElectrons()
        for a in expanded.GetAtoms()
    ):
        raise ValueError("Unexpected valence or radical after adding explicit hydrogen")
    return expanded


def _tree(m, root):
    # A nonbacktracking walk in a tree never repeats. In a monocycle with a
    # cyclic root its only possible first repeat is the root itself.
    atoms = [root]
    parents = [-1]
    children = [[]]
    j = 0
    while j < len(atoms):
        v = atoms[j]
        parent = parents[j]
        if not (j and v == root):
            for other in m.GetAtomWithIdx(v).GetNeighbors():
                u = other.GetIdx()
                if parent >= 0 and u == atoms[parent]:
                    continue
                children[j].append(len(atoms))
                atoms.append(u)
                parents.append(j)
                children.append([])
        j += 1
    return atoms, parents, children


def _strict_witnesses(m, root, tags):
    if not tags:
        return {}
    atoms, parents, children = _tree(m, root)
    zs = [m.GetAtomWithIdx(i).GetAtomicNum() for i in atoms]
    inward = {}
    needed = [False] * len(atoms)
    for j in reversed(range(len(atoms))):
        needed[j] = not (j and atoms[j] == root) and (
            atoms[j] in tags or any(needed[k] for k in children[j])
        )
        inward[j] = (
            ((6,), (0, 0, 0))
            if j and atoms[j] == root
            else _combine(zs[j], [inward[k] for k in children[j]])
        )
    back = {}
    selected = {}
    for j, v in enumerate(atoms):
        if not needed[j]:
            continue
        branches = {k: inward[k] for k in children[j]}
        if j:
            branches[parents[j]] = back.pop(j)
        if v in tags and v not in selected and len(set(branches.values())) == 4:
            frame = tuple(a.GetIdx() for a in m.GetAtomWithIdx(v).GetNeighbors())
            priority = tuple(
                atoms[k] for k in sorted(branches, key=branches.get, reverse=True)
            )
            walk = []
            t = j
            while t >= 0:
                walk.append(atoms[t])
                t = parents[t]
            selected[v] = Witness(v, tuple(reversed(walk)), frame, priority)
            if len(selected) == len(tags):
                break
        for k in children[j]:
            if needed[k]:
                back[k] = _combine(
                    zs[j], [key for node, key in branches.items() if node != k]
                )
    return selected


def _compile(m, root, fallback=False):
    tags = {a.GetIdx() for a in m.GetAtoms() if a.GetChiralTag() in (CW, CCW)}
    selected = _strict_witnesses(m, root, tags)
    rings = m.GetRingInfo().AtomRings()
    if fallback and tags - selected.keys() == {root} and rings:
        others = sorted(
            i for i in rings[0] if i != root and m.GetAtomWithIdx(i).GetAtomicNum() == 6
        )
        for other in others:
            found = _strict_witnesses(m, other, {root})
            if found:
                selected.update(found)
                break
    if tags != selected.keys():
        raise ValueError(
            f"No occurrence with four strict Rule 1a ranks for tagged atoms {sorted(tags - selected.keys())}"
        )
    return Certificate(root, tuple(selected[i] for i in sorted(selected)))


def compile_certificate(mol, root: int) -> Certificate:
    """Choose the first breadth-first strictly ranked occurrence of every tagged carbon."""
    return _compile(_prepare(mol, root), root)


def encode(mol, root: int) -> tuple[Certificate, str]:
    """Compile witnesses and read their uppercase occurrence letters from the specified tags."""
    m = _prepare(mol, root)
    cert = _compile(m, root)
    return cert, cert.encode_hands(
        {i: m.GetAtomWithIdx(i).GetChiralTag() == CW for i in cert.centers}
    )


def _primary(mol, requested):
    if requested is not None:
        return requested
    if mol is None or not mol.GetNumAtoms():
        raise ValueError("Expected a nonempty molecule")
    candidate = Chem.Mol(mol)
    rings = tuple(Chem.GetSymmSSSR(candidate))
    if len(rings) > 1:
        raise ValueError("Polycyclic CIP expansions are outside this reader")
    available = (
        sorted(i for i in rings[0] if candidate.GetAtomWithIdx(i).GetAtomicNum() == 6)
        if rings
        else list(range(candidate.GetNumAtoms()))
    )
    if not available:
        raise ValueError("No supported carbon root on the ring")
    return min(
        available,
        key=lambda i: (candidate.GetAtomWithIdx(i).GetChiralTag() != UNSPEC, i),
    )


def compile_cover(mol, root: int | None = None) -> Certificate:
    """Use one expansion and, if needed, a second solely for a non-strict primary focus.

    Without a specified root, prefer an untagged ring carbon on a cycle. If
    the only missing witness is the primary ring carbon, seek a strictly
    ranked occurrence of it in another ring carbon's expansion. The recorded
    walk starts at the actual root of each witness. Reject uncovered tags.
    """
    root = _primary(mol, root)
    return _compile(_prepare(mol, root), root, fallback=True)


def encode_cover(mol, root: int | None = None) -> tuple[Certificate, str]:
    """Return a one- or two-root certificate and occurrence letters in atom-index order."""
    root = _primary(mol, root)
    m = _prepare(mol, root)
    cert = _compile(m, root, fallback=True)
    return cert, cert.encode_hands(
        {i: m.GetAtomWithIdx(i).GetChiralTag() == CW for i in cert.centers}
    )
