"""Canonical record for a localized molecular graph with registered stereo frames.

Requires RDKit and igraph 0.11.9 (BLISS). Accepts individual ordinary SMILES,
including disconnected components and directed dative bonds. Atom maps are
registration metadata and are ignored. Hydrogen vertices are made explicit.
Supported frames: tetrahedral, fully occupied SP/TB/OH, and two-ended alkene
geometry. A single ligand plus lone pair at an imine N is also supported.
Output equality compares the specified connection tables and local frames.
It does not assess feasibility, stability, or conformational equivalence.
"""
import argparse
import json
import re
from itertools import permutations

import igraph
from coordination_frames import (
    coordination_kind,
    decode_coordination_frame,
    proper_site_permutations,
)
from rdkit import Chem

CT = Chem.ChiralType
BT = Chem.BondType
BS = Chem.BondStereo
SLASHES = {Chem.BondDir.ENDUPRIGHT, Chem.BondDir.ENDDOWNRIGHT}
EVEN4 = tuple(p for p in permutations(range(4))
              if sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)) % 2 == 0)
AXIS = ((0,1,2,3,4,5), (0,1,3,2,5,4), (1,0,4,5,2,3), (1,0,5,4,3,2))
TETRA = {CT.CHI_TETRAHEDRAL_CCW, CT.CHI_TETRAHEDRAL_CW}
COORD = {CT.CHI_SQUAREPLANAR, CT.CHI_TRIGONALBIPYRAMIDAL, CT.CHI_OCTAHEDRAL}
GEOMETRY = {BS.STEREOCIS, BS.STEREOZ, BS.STEREOTRANS, BS.STEREOE}
BONDS = {BT.SINGLE, BT.DOUBLE, BT.TRIPLE, BT.QUADRUPLE, BT.AROMATIC, BT.DATIVE}


class _FrameGraph:
    def __init__(self):
        self.colors = []
        self.edges = []
        self.frames = []

    def vertex(self, *color):
        idx = len(self.colors)
        self.colors.append(color)
        return idx

    def vacancy(self, center):
        idx = self.vertex("virtual")
        self.edges.append((center, idx))
        return idx

    def frame(self, owner, kind, ports, group):
        self.frames.append((owner, kind, ports, group))
        # Each orbit tuple has a common owner and distinct positional roles.
        # This also allows bond-centered frames whose endpoints can exchange.
        for perm in group:
            row = self.vertex("tuple", kind)
            self.edges.append((owner, row))
            for k, slot in enumerate(perm):
                role = self.vertex("slot", kind, k)
                self.edges.extend(((row, role), (role, ports[slot])))

    def canonical_numbers(self):
        colors = {c: i for i, c in enumerate(sorted(set(self.colors)))}
        graph = igraph.Graph(n=len(self.colors), edges=self.edges)
        return graph.canonical_permutation(color=[colors[c] for c in self.colors], sh="fl")


# Skip bracket contents, where digits denote isotopes, H counts or atom
# properties. RDKit also accepts %(...) for ring numbers larger than 99.
_CLOSURES = re.compile(r"\[[^\]]*\]|(->|<-|[-=#:$/\\~])?(%\([0-9]+\)|%[0-9]{2}|[0-9])")
_REVERSE_BOND = {"/": "\\", "\\": "/", "->": "<-", "<-": "->"}


def _check_ring_bonds(text):
    pending = {}
    for token in _CLOSURES.finditer(text):
        symbol, label = token.groups()
        if label is None:
            continue
        number = int(label.strip("%()"))
        if number not in pending:
            pending[number] = symbol
            continue
        first = pending.pop(number)
        if first is None or symbol is None:
            continue
        # The closing token is viewed from the other atom. A plain single
        # bond can agree with one directional single-bond annotation.
        closing = _REVERSE_BOND.get(symbol, symbol)
        if first != closing and not ("-" in (first, closing)
                                     and {first, closing} <= {"-", "/", "\\"}):
            raise ValueError(f"conflicting ring-closure bond annotations for ring {number}")


def _parse(text, *, stated_tetrahedra=False):
    if not isinstance(text, str) or not text or any(c.isspace() for c in text) or "|" in text:
        raise ValueError("expected one ordinary SMILES string")
    if not Chem.GetAllowNontetrahedralChirality():
        raise ValueError("RDKit non-tetrahedral stereo recognition must be enabled")
    # In ordinary SMILES an atom map is the terminal bracket property. Erase
    # it before stereo perception so a map cannot break a chemical symmetry.
    text = re.sub(r":\d+(?=\])", "", text)
    _check_ring_bonds(text)
    # RDKit stores isotope, explicit-H count and formal charge in narrow
    # integer fields. Even the unsanitized parser can already have wrapped.
    for bracket in re.findall(r"\[([^\]]*)\]", text):
        isotope = re.match(r"[0-9]+", bracket)
        hydrogens = re.search(r"H([0-9]+)(?=[+-]|$)", bracket)
        charge = re.search(r"[+-][0-9]+", bracket)
        if ((isotope and int(isotope[0]) > 65535)
                or (hydrogens and int(hydrogens[1]) > 255)
                or (charge and not -128 <= int(charge[0]) <= 127)):
            raise ValueError("numeric atom annotation exceeds RDKit's representable range")
    params = Chem.SmilesParserParams()
    params.parseName = False
    params.allowCXSMILES = False
    params.removeHs = False
    mol = Chem.MolFromSmiles(text, params)
    if mol is None or not mol.GetNumAtoms():
        raise ValueError("invalid or empty SMILES")
    # Sanitization can choose which isotope receives a charge in a neutral
    # nitro spelling, or replace an explicit covalent metal bond by a dative
    # bond. Keep aromatic perception but require these localized inputs to
    # state their charges and coordination bond types explicitly.
    params.sanitize = False
    raw = Chem.MolFromSmiles(text, params)
    if raw is None:
        raise ValueError("invalid unsanitized SMILES")
    if any(a.GetFormalCharge() != b.GetFormalCharge()
           for a, b in zip(raw.GetAtoms(), mol.GetAtoms(), strict=True)):
        raise ValueError("sanitization changes atom charges; state localized formal charges explicitly")
    for bond in raw.GetBonds():
        parsed = mol.GetBondBetweenAtoms(bond.GetBeginAtomIdx(), bond.GetEndAtomIdx())
        if (bond.GetBondType() == BT.DATIVE) != (parsed.GetBondType() == BT.DATIVE):
            raise ValueError("sanitization changes a coordination bond; specify the dative bond explicitly")
    if stated_tetrahedra:
        # Compare the supplied local configurations even if a perception
        # step treats some of them as redundant. Require the original port
        # order and an ordinary four-coordinate domain for each copied tag.
        for before, after in zip(raw.GetAtoms(), mol.GetAtoms(), strict=True):
            tag = before.GetChiralTag()
            if tag not in TETRA:
                continue
            if (after.GetTotalDegree() != 4
                    or [a.GetIdx() for a in before.GetNeighbors()]
                    != [a.GetIdx() for a in after.GetNeighbors()]):
                raise ValueError("cannot transport the stated tetrahedral ports")
            after.SetChiralTag(tag)
    # Refuse unsupported or discarded atom annotations rather than treating
    # an unread specification as an unassigned atom.
    atom_marks = re.findall(r"@@|@[A-Z]{2}\d*|@", text)
    if any(not re.fullmatch(r"@@?|@TH[12]|@SP[1-3]|@TB\d+|@OH\d+", m) for m in atom_marks):
        raise ValueError("unsupported or unspecified atom stereo tag")
    if len(atom_marks) != sum(a.GetChiralTag() != CT.CHI_UNSPECIFIED for a in mol.GetAtoms()):
        raise ValueError("atom stereo annotation was discarded during parsing")
    if "/" in text or "\\" in text:
        assigned = {i for b in mol.GetBonds() if b.GetStereo() in GEOMETRY
                    for i in (b.GetBeginAtomIdx(), b.GetEndAtomIdx())}
        raw_slashes = [b for b in raw.GetBonds() if b.GetBondDir() in SLASHES]
        if (not raw_slashes or any(b.GetBeginAtomIdx() not in assigned and b.GetEndAtomIdx() not in assigned
                                   for b in raw_slashes)):
            raise ValueError("directional bond has no supported double-bond assignment")
        for b in raw.GetBonds():
            if b.GetBondType() != BT.DOUBLE:
                continue
            ends = (b.GetBeginAtom(), b.GetEndAtom())
            marked = all(any(side.GetBondDir() in SLASHES for side in a.GetBonds()) for a in ends)
            parsed = mol.GetBondBetweenAtoms(*(a.GetIdx() for a in ends))
            if marked and parsed.GetStereo() not in GEOMETRY:
                raise ValueError("two-sided carrier markings lost their assignment in parsing")
    return Chem.AddHs(mol)


def _atom_frame(graph, atom):
    center = atom.GetIdx()
    tag = atom.GetChiralTag()
    if tag in COORD:
        kind = coordination_kind(atom)
        graph.frame(center, kind, decode_coordination_frame(atom), proper_site_permutations(kind))
    elif tag in TETRA:
        ports = [a.GetIdx() for a in atom.GetNeighbors()]
        if len(ports) == 3:
            ports.append(graph.vacancy(center))
        if len(ports) != 4:
            raise ValueError("tetrahedral frame needs four slots")
        if tag == CT.CHI_TETRAHEDRAL_CW:
            ports[0], ports[1] = ports[1], ports[0]
        graph.frame(center, "TH", tuple(ports), EVEN4)
    elif tag != CT.CHI_UNSPECIFIED:
        raise ValueError(f"unsupported atom stereo {tag}")


def _axis_frame(graph, bond, owner):
    u, v = bond.GetBeginAtom(), bond.GetEndAtom()
    refs = list(bond.GetStereoAtoms())
    if (bond.GetBondType() != BT.DOUBLE or len(refs) != 2
            or any(a.GetAtomicNum() not in (6, 7) for a in (u, v))):
        raise ValueError("expected a configured two-ended carbon or nitrogen double bond")
    ports = [u.GetIdx(), v.GetIdx()]
    for a, b, ref in ((u, v, refs[0]), (v, u, refs[1])):
        side = [w.GetIdx() for w in a.GetNeighbors() if w.GetIdx() != b.GetIdx()]
        if len(side) == 1 and a.GetAtomicNum() == 7 and a.GetFormalCharge() == 0:
            side.append(graph.vacancy(a.GetIdx()))
        if len(side) != 2 or ref not in side:
            raise ValueError("unsupported alkene or imine carrier frame")
        ports.extend((ref, next(w for w in side if w != ref)))
    if bond.GetStereo() in (BS.STEREOE, BS.STEREOTRANS):
        ports[-2], ports[-1] = ports[-1], ports[-2]
    graph.frame(owner, "DB", tuple(ports), AXIS)


def molecular_key(smiles, *, stated_tetrahedra=False):
    """Compare full records. Optionally retain stated four-port tetrahedral tags."""
    mol = _parse(smiles, stated_tetrahedra=stated_tetrahedra)
    graph = _FrameGraph()
    for atom in mol.GetAtoms():
        if atom.GetAtomicNum() == 0 or atom.HasQuery():
            raise ValueError("expected ordinary elemental atoms")
        graph.vertex("atom", atom.GetAtomicNum(), atom.GetIsotope(), atom.GetFormalCharge(),
                     atom.GetNumRadicalElectrons(), int(atom.GetIsAromatic()))
    bonds = []
    for bond in mol.GetBonds():
        kind = bond.GetBondType()
        if kind not in BONDS:
            raise ValueError(f"unsupported bond type {kind}")
        u, v = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        owner = graph.vertex("bond", str(kind))
        if kind == BT.DATIVE:
            donor = graph.vertex("donor")
            graph.edges.extend(((u, donor), (donor, owner), (owner, v)))
        else:
            graph.edges.extend(((u, owner), (owner, v)))
        bonds.append((str(kind), u, v))
        if bond.GetStereo() in GEOMETRY:
            _axis_frame(graph, bond, owner)
        elif bond.GetStereo() != BS.STEREONONE:
            raise ValueError(f"unsupported bond stereo {bond.GetStereo()}")
    for atom in mol.GetAtoms():
        _atom_frame(graph, atom)

    numbers = graph.canonical_numbers()
    atoms = sorted(range(mol.GetNumAtoms()), key=numbers.__getitem__)
    index = {a: i for i, a in enumerate(atoms)}
    atoms_record = [graph.colors[i][1:] for i in atoms]
    bonds_record = []
    for kind, u, v in bonds:
        ends = [index[u], index[v]]
        if kind != "DATIVE":
            ends.sort()
        bonds_record.append((kind, *ends))
    frames = []
    for owner, kind, ports, group in graph.frames:
        # -1 denotes the private virtual port at the corresponding center.
        canonical = min(tuple(index.get(ports[i], -1) for i in perm) for perm in group)
        frames.append((kind, index.get(owner, -1), canonical))
    return json.dumps(["frame-1", atoms_record, sorted(bonds_record), sorted(frames)],
                      separators=(",", ":"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    parser.add_argument("--compare", metavar="SMILES", help="compare two records for stereo isomorphism")
    args = parser.parse_args()
    try:
        key = molecular_key(args.smiles)
        if args.compare is None:
            print(key)
        else:
            print(json.dumps({"equivalent": key == molecular_key(args.compare)}))
    except (ValueError, RuntimeError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    main()
