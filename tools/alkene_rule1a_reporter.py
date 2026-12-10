"""Certify a fresh-root constitutional ligand comparison by ordinary acyclic tetrahedral CIP.

Bond and atom indices follow the parsed SMILES, retaining literal [H]. Implicit H
atoms get appended indices in the reported ports. By default a tie exhausts Rule 1a only.
The returned reporter SMILES encodes the clockwise comparison frame. Neither the
probe nor a strict endpoint order asserts that a physical alkene geometry exists.
Selected paths use explicit single, double and triple bonds. The default accounts
for Centres 1.0 mancude bond-copy atomic numbers on the whole neutral input.
Use localized=True to read the literal endpoint element on every bond copy.
"""
import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction
import json

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


# Positive true entries outrank the carbon used for origin grafts. Phosphonium
# has four single-bond valence slots, also when phantom children are implicit H.
PROXY_Z = {1: 9, 6: 14, 7: 15, 8: 32}
# The neutral C/N ring average has at most three C/N neighbours. Insert its
# three possible nonintegral ranks while retaining the Br/H reference frame.
FRACTIONAL_PROXY_Z = {1: 9, 6: 14, Fraction(19, 3): 15, Fraction(13, 2): 16,
                      Fraction(20, 3): 32, 7: 33, 8: 34}
SOURCE_VALENCE = {1: 1, 6: 4, 7: 3, 8: 2}


@dataclass(frozen=True)
class Result:
    status: str
    ports: tuple[int, int]
    sphere: int
    senior: int | None = None
    clockwise: str | None = None
    reporter_smiles: str | None = None


class ReporterLimit(ValueError):
    """The requested reporter exceeds the atom budget."""


def _copy_overrides(m, focus, domain, localized):
    """Map directed bond copies whose Centres Rule 1a label differs from the endpoint Z."""
    if localized:
        return {}
    candidates = []
    for idx in domain:
        atom = m.GetAtomWithIdx(idx)
        if idx != focus and atom.IsInRing():
            candidates.extend((idx, bond.GetOtherAtomIdx(idx)) for bond in atom.GetBonds()
                              if bond.GetBondType() == Chem.BondType.DOUBLE)
    if not candidates:
        return {}
    # Stock requires a ring seed to start averaging. This also preserves inert
    # spectators outside the neutral preprocessing domain when no seed is possible.
    if not any(atom.IsInRing() and (atom.GetFormalCharge() or atom.GetAtomicNum() in (7, 15, 33))
               for atom in m.GetAtoms()):
        return {}
    from neutral_mancude import atom_fractions

    fractions = atom_fractions(m)
    changed = {}
    for idx, other in candidates:
        num, den = fractions[idx]
        if den > 1:
            label = Fraction(num, den)
            if label != m.GetAtomWithIdx(other).GetAtomicNum():
                if label not in FRACTIONAL_PROXY_Z:
                    raise ValueError(f"No exact reporter proxy for duplicate label {label}")
                changed[idx, other] = label
    return changed


def _probe(mol, focus, ports, depth, max_atoms, duplicates=None, real=None, *, copy_labels=None):
    proxies = FRACTIONAL_PROXY_Z if copy_labels else PROXY_Z
    copy_labels = copy_labels or {}
    rw = Chem.RWMol()
    root = rw.AddAtom(Chem.Atom(6))

    def attach(parent, z):
        if rw.GetNumAtoms() >= max_atoms:
            raise ReporterLimit("Reporter atom budget exhausted")
        atom = Chem.Atom(z)
        if z in (15, 33):
            atom.SetFormalCharge(1)
        node = rw.AddAtom(atom)
        rw.AddBond(parent, node, Chem.BondType.SINGLE)
        return node

    attach(root, 35)
    attach(root, 1)
    pending = []
    for port in ports:
        node = attach(root, proxies[mol.GetAtomWithIdx(port).GetAtomicNum()])
        pending.append((node, (focus, port)))
    exhausted = True
    while pending:
        node, path = pending.pop()
        if real is not None:
            real[node] = path[-1]
        atom = mol.GetAtomWithIdx(path[-1])
        if atom.GetAtomicNum() == 1:
            continue
        if len(path) - 1 == depth:
            exhausted = False
            continue
        for bond in atom.GetBonds():
            other = bond.GetOtherAtom(atom)
            idx = other.GetIdx()
            element = other.GetAtomicNum()
            z = proxies[element]
            if idx != path[-2]:
                child = attach(node, z)
                if idx not in path:
                    pending.append((child, (*path, idx)))
                elif duplicates is not None:
                    duplicates[child] = len(path), len(path) - path.index(idx)
            for _ in range(int(bond.GetBondTypeAsDouble()) - 1):
                copy_z = proxies[copy_labels.get((path[-1], idx), element)]
                copy = attach(node, copy_z)
                if duplicates is not None:
                    duplicates[copy] = len(path), 0
    probe = rw.GetMol()
    Chem.SanitizeMol(probe)
    return probe, exhausted


def _origins_determined_by_sphere(base, occurrences):
    """Can the mark of every duplicate be recovered from its element and sphere?

    Every true non-H occurrence in this domain has at least one positive child.
    Complete Rule 1a trees already identify duplicate nodes, including bond copies.
    """
    seen = {}
    for node, (sphere, span) in occurrences.items():
        key = sphere, base.GetAtomWithIdx(node).GetAtomicNum()
        if seen.setdefault(key, span) != span:
            return False
    return True


def _origin_layout(occurrences):
    by_sphere = {}
    for sphere, span in occurrences.values():
        if span:
            by_sphere.setdefault(sphere, set()).add(span)
    ranks = {sphere: {span: i for i, span in enumerate(sorted(spans), 1)}
             for sphere, spans in by_sphere.items()}
    largest = max((len(level) for level in ranks.values()), default=1)
    leaves = 1 << (largest - 1).bit_length()
    return ranks, leaves


def _origin_probe(base, occurrences, cutoff, max_atoms):
    """Encode ring-return ranks with 13C counts at a common distance from every duplicate.

    occurrences maps each duplicate proxy index to (sphere, ring span or zero).
    Keep the *complete* Rule 1a reporter and graft the same structure at each
    duplicate, including all unmarked bond copies. Only isotope positions vary.
    """
    ranks, leaves = _origin_layout(occurrences)
    if base.GetNumAtoms() + len(occurrences) * (2 * leaves - 1) > max_atoms:
        raise ReporterLimit("Origin reporter atom budget exhausted")
    rw = Chem.RWMol(base)
    for duplicate, (sphere, span) in occurrences.items():
        count = ranks[sphere][span] if span and sphere <= cutoff else 0
        pending = [(duplicate, leaves, count)]
        while pending:
            parent, width, heavy = pending.pop()
            carbon = Chem.Atom(6)
            if width == 1 and heavy:
                carbon.SetIsotope(13)
            idx = rw.AddAtom(carbon)
            rw.AddBond(parent, idx, Chem.BondType.SINGLE)
            if width > 1:
                half = width // 2
                pending.append((idx, half, max(0, heavy - half)))
                pending.append((idx, half, min(heavy, half)))
    probe = rw.GetMol()
    Chem.SanitizeMol(probe)
    return probe


def _equal_arms(probe):
    """Rooted tree isomorphism for our unconfigured, single-bond acyclic arms.

    All children in the constructed reporter have larger indices than their parent.
    Intern complete unordered labelled subtrees in reverse attachment order.
    """
    classes = {}
    ids = [0] * probe.GetNumAtoms()
    for idx in range(probe.GetNumAtoms() - 1, 0, -1):
        atom = probe.GetAtomWithIdx(idx)
        kids = tuple(sorted(ids[n.GetIdx()] for n in atom.GetNeighbors() if n.GetIdx() > idx))
        key = atom.GetAtomicNum(), atom.GetIsotope(), atom.GetTotalNumHs(), kids
        ids[idx] = classes.setdefault(key, len(classes) + 1)
    _, _, a, b = (n.GetIdx() for n in probe.GetAtomWithIdx(0).GetNeighbors())
    return ids[a] == ids[b]


def _hand(probe):
    root = probe.GetAtomWithIdx(0)
    if root.HasProp("_CIPCode"):
        root.ClearProp("_CIPCode")
    root.SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CW)
    if _equal_arms(probe):
        return None
    rdCIPLabeler.AssignCIPLabels(probe, atomsToLabel=[0])
    hand = root.GetProp("_CIPCode") if root.HasProp("_CIPCode") else None
    if hand not in (None, "R", "S"):
        raise ValueError(f"Unexpected reporter descriptor {hand}")
    return hand


def _strict(status, ports, sphere, hand, probe):
    return Result(status, ports, sphere, ports[0 if hand == "R" else 1],
                  hand, Chem.MolToSmiles(probe))


def compare(mol, bond_index, focus, *, max_depth=32, max_atoms=100_000, origins=False, localized=False):
    """Read Rule 1a and, if requested, the fresh-root Centres 1.0 origin comparison.

    A strict origin result gives the source sphere at which the first ring mark
    decides and a single-bond acyclic reporter SMILES with stable carbon isotopes.
    The input molecule's isotopes are immaterial to both requested stages.
    """
    if mol is None or not 0 <= bond_index < mol.GetNumBonds():
        raise ValueError("Expected a valid molecule and bond index")
    m = _expanded(mol)
    _validate_domain(m, range(m.GetNumAtoms()))
    ports = _alkene_ports(m, bond_index, focus)
    domain = _carrier_atoms(m, focus, ports)
    return _read_ports(m, focus, ports, max_depth, max_atoms, origins, domain, localized)


def _alkene_ports(m, bond_index, focus):
    if not 0 <= bond_index < m.GetNumBonds():
        raise ValueError("Expected a valid bond index")
    axis = m.GetBondWithIdx(bond_index)
    if axis.GetBondType() != Chem.BondType.DOUBLE or focus not in (
            axis.GetBeginAtomIdx(), axis.GetEndAtomIdx()):
        raise ValueError("Choose a double bond and one of its ends")
    for end in (axis.GetBeginAtom(), axis.GetEndAtom()):
        if end.GetAtomicNum() != 6 or end.GetDegree() != 3:
            raise ValueError("Expected an ordinary alkene with two exterior carriers at each end")
    return tuple(b.GetOtherAtomIdx(focus) for b in m.GetAtomWithIdx(focus).GetBonds()
                  if b.GetIdx() != bond_index)


def _expanded(mol):
    if mol is None:
        raise ValueError("Expected a molecule")
    if (mol.HasProp("_molLinkNodes")
            or any(b.HasProp("_MolFileBondEndPts") for b in mol.GetBonds())
            or any(g.GetProp("TYPE") in {"SRU", "MON", "COP", "CRO", "MOD", "MER", "ANY"}
                   for g in Chem.GetMolSubstanceGroups(mol))):
        raise ValueError("Enumerate variable connectivity before comparing ligands")
    m = Chem.Mol(mol)
    Chem.SanitizeMol(m)
    return Chem.AddHs(m)


def _validate_domain(m, indices):
    for i in indices:
        a = m.GetAtomWithIdx(i)
        if (a.HasQuery() or a.GetAtomicNum() not in SOURCE_VALENCE or a.GetFormalCharge() or a.GetNumRadicalElectrons()
                or a.GetTotalValence() != SOURCE_VALENCE[a.GetAtomicNum()]):
            raise ValueError("Expected neutral closed-shell H/C/N/O atoms of ordinary valence in the compared paths")
        if any(b.HasQuery() or b.GetBondType() not in (Chem.BondType.SINGLE, Chem.BondType.DOUBLE,
                                      Chem.BondType.TRIPLE) for b in a.GetBonds()):
            raise ValueError("Expected localized single, double or triple bonds")


def compare_carriers(mol, focus, ports, *, max_depth=32, max_atoms=100_000, origins=False, localized=False):
    """Compare two single-bond ligands of a fresh neutral carbon root, including tetrahedral roots.

    Selected exterior components must contain ordinary, localized H/C/N/O atoms. Spectators accessible
    only by passing back through the root may contain other elements. If selected copies require
    global mancude preprocessing, that pass admits neutral H/C/N/O and monovalent halogens.
    Atom indices refer to the H-expanded input. The hand belongs to the comparison probe.
    """
    m = _expanded(mol)
    ports = tuple(ports)
    domain = _carrier_domain(m, focus, ports)
    return _read_ports(m, focus, ports, max_depth, max_atoms, origins, domain, localized)


def _carrier_atoms(m, focus, ports, *, carbon_root=True):
    if (type(focus) is not int or not 0 <= focus < m.GetNumAtoms() or len(ports) != 2
            or any(type(p) is not int for p in ports) or ports[0] == ports[1]):
        raise ValueError("Expected an in-range root and two distinct carrier indices")
    if carbon_root and m.GetAtomWithIdx(focus).GetAtomicNum() != 6:
        raise ValueError("Expected a carbon root")
    for port in ports:
        bond = m.GetBondBetweenAtoms(focus, port) if 0 <= port < m.GetNumAtoms() else None
        if bond is None or bond.GetBondType() != Chem.BondType.SINGLE:
            raise ValueError("Expected two carriers singly bonded to the root")
    seen = {focus}
    stack = list(ports)
    while stack:
        i = stack.pop()
        if i not in seen:
            seen.add(i)
            stack.extend(a.GetIdx() for a in m.GetAtomWithIdx(i).GetNeighbors()
                         if a.GetIdx() not in seen)
    return seen


def _carrier_domain(m, focus, ports):
    seen = _carrier_atoms(m, focus, ports)
    _validate_domain(m, seen)
    return seen


def _read_ports(m, focus, ports, max_depth, max_atoms, origins, domain, localized):
    if min(max_depth, max_atoms) < 1:
        raise ValueError("Depth and atom budgets must be positive")
    copies = _copy_overrides(m, focus, domain, localized)
    options = {"copy_labels": copies} if copies else {}
    for depth in range(1, max_depth + 1):
        duplicates = {} if origins else None
        probe, full = _probe(m, focus, ports, depth, max_atoms, duplicates, **options)
        hand = _hand(probe)
        if hand:
            return _strict("strict", ports, depth, hand, probe)
        if full:
            if not origins:
                return Result("rule_1a_tie", ports, depth)
            if _origins_determined_by_sphere(probe, duplicates):
                return Result("through_centres_1b_tie", ports, depth)
            for sphere in sorted({d for d, span in duplicates.values() if span}):
                marked = _origin_probe(probe, duplicates, sphere, max_atoms)
                hand = _hand(marked)
                if hand:
                    return _strict("strict_centres_1b", ports, sphere, hand, marked)
            return Result("through_centres_1b_tie", ports, depth)
    return Result("depth_limit", ports, max_depth)


def from_smiles(smiles):
    params = Chem.SmilesParserParams()
    params.removeHs = False
    params.parseName = False
    return Chem.MolFromSmiles(smiles, params)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--bond", type=int, help="compare both exterior carriers of this alkene")
    mode.add_argument("--ports", nargs=2, type=int, metavar=("A", "B"),
                      help="compare two single-bond ligands at the designated carbon root")
    parser.add_argument("--end", required=True, type=int)
    parser.add_argument("--max-depth", type=int, default=32)
    parser.add_argument("--max-atoms", type=int, default=100_000)
    parser.add_argument("--origins", action="store_true",
                        help="also test fresh-root Centres 1.0 duplicate-origin priority")
    parser.add_argument("--localized", action="store_true", help="use literal bond-copy elements")
    args = parser.parse_args()
    try:
        mol = from_smiles(args.smiles)
        options = dict(max_depth=args.max_depth, max_atoms=args.max_atoms, origins=args.origins, localized=args.localized)
        if args.ports is None:
            result = compare(mol, args.bond, args.end, **options)
        else:
            result = compare_carriers(mol, args.end, args.ports, **options)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(asdict(result), indent=2))
