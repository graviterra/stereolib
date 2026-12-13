"""Construct and independently read a molecular record for a signed site action.

The writer uses cosets. The reader sees the uncoloured heavy-atom skeleton
first and checks that every automorphism respects the atoms, bond types and
unsigned local templates. Only then is the induced signed action reported.
An optional list of atom indices orders the result, never constrains a map.
"""

import argparse
import json
from pathlib import Path

import igraph
from coordination_frames import decode_coordination_frame, proper_site_permutations
from frame_orbit import _relative_ports
from rdkit import Chem
from site_action import PORTS, expand
from stereo_frame_key import EVEN4, GEOMETRY
from stereo_frame_smiles import _atom_frame, _axis_frame, _orbit

BT = Chem.BondType
CT = Chem.ChiralType
METALS = {"OH": (27, 3), "SP": (78, 2)}


class Builder:
    def __init__(self, sites):
        self.mol = Chem.RWMol()
        self.sites = sites
        self.frames = []
        for kind in sites:
            if kind == "DB":
                a, b = self.atom(), self.atom()
                self.mol.AddBond(a, b, BT.DOUBLE)
                centers = (a, b)
            elif kind in METALS:
                centers = (self.atom(*METALS[kind]),)
            else:
                centers = (self.atom(15 if kind == "TB" else 6),)
            self.frames.append((centers, [None] * PORTS[kind]))

    def atom(self, z=6, charge=0):
        a = Chem.Atom(z)
        if charge:
            a.SetFormalCharge(charge)
            a.SetNoImplicit(True)
        return self.mol.AddAtom(a)

    def path(self, u, v, length=4):
        if isinstance(u, tuple):
            i, j = u
            kind = self.sites[i]
            centers, ports = self.frames[i]
            if ports[j] is not None:
                raise ArithmeticError("duplicate port")
            site = centers[int(kind == "DB" and j >= 2)]
            if kind in METALS:
                u = self.atom(7)
                self.mol.AddBond(u, site, BT.DATIVE)
            else:
                u = self.atom()
                self.mol.AddBond(site, u, BT.SINGLE)
            ports[j] = u
            length -= 1
        for _ in range(length - 1):
            w = self.atom()
            self.mol.AddBond(u, w, BT.SINGLE)
            u = w
        self.mol.AddBond(u, v, BT.SINGLE)

    def split(self, attachments):
        """One splitter with a distinguishable trivalent inlet for each request."""
        # At a strict inclusion K < H, the smaller terminal sends all
        # three wires into a splitter on H's branch. End the inlet path
        # on that branch: ending on a cluster of three wires to the same
        # terminal would leave the cluster hanging from a bridge.
        if len(attachments) == 4:
            owners = [a[0] if isinstance(a, tuple) else a for a in attachments]
            attachments = [
                a
                for _, a in sorted(
                    zip(owners, attachments, strict=True),
                    key=lambda pair: -owners.count(pair[0]),
                )
            ]
        node = self.atom()
        current = node
        for edge in attachments[:-1]:
            hub = self.atom()
            self.path(hub, current, 5)
            self.path(edge, hub)
            current = hub
        self.path(attachments[-1], current, 5 if len(attachments) > 1 else 4)
        return node

    def regular(self, group, leaves):
        # Short paths with lengths 1,2,3,...,3 orient each cycle.
        width = 2 * len(group.gens) + len(leaves)
        if width < 3:
            raise ArithmeticError("not enough anchor positions")
        blocks = [[self.atom() for _ in range(width)] for _ in group.all]
        for g, block in enumerate(blocks):
            for i, v in enumerate(block):
                self.path(block[i - 1], v, min(3, i + 1))
            for j, gen in enumerate(group.gens):
                self.path(block[2 * j], blocks[group.mul[g][gen]][2 * j + 1])
            for j, ends in enumerate(leaves):
                self.path(ends[g], block[2 * len(group.gens) + j])

    def assign(self):
        self.mol.UpdatePropertyCache(strict=True)
        for kind, (centers, ports) in zip(self.sites, self.frames, strict=True):
            if None in ports:
                raise ArithmeticError("unfilled port")
            if kind == "DB":
                _axis_frame(self.mol, (*centers, *ports))
            elif kind in ("CH", "TC"):
                atom = self.mol.GetAtomWithIdx(centers[0])
                if kind == "CH":
                    atom.SetNumExplicitHs(1)
                    atom.SetNoImplicit(True)
                _atom_frame(
                    self.mol,
                    "TH",
                    centers[0],
                    _orbit(tuple(ports) + ((-1,) if kind == "CH" else ()), EVEN4),
                )
            else:
                _atom_frame(
                    self.mol,
                    kind,
                    centers[0],
                    _orbit(ports, proper_site_permutations(kind)),
                )
        self.mol.UpdatePropertyCache(strict=True)
        Chem.SetDoubleBondNeighborDirections(self.mol)


def construct(group, *, independent=False):
    if not group.report()["realizable"]:
        raise ValueError("a site stabilizer contains a forbidden prime")
    shared = None if independent else group.shared()
    common = None if shared is None else shared[0]
    build = Builder(group.sites)
    pending = [
        request for orbit in group.orbits for request in group.requests(orbit, common)
    ]
    leaves = []
    while pending:
        k = max(range(len(pending)), key=lambda j: len(pending[j][0]))
        K, ends = pending.pop(k)
        if len(K) == 1:
            leaves.append(ends)
            continue
        requests = [ends]
        if common:
            requests.extend(row for L, row in pending if L == K)
            pending = [(L, row) for L, row in pending if L != K]
        owner = group.cosets(K)
        level = {}
        for g in group.all:
            if g == owner[g]:
                level[g] = build.split([row[g] for row in requests])
        below = group.step(K, common if common and len(common) < len(K) else ())
        pending.append((below, [level[owner[g]] for g in group.all]))
    build.regular(group, leaves)
    build.assign()
    return build


def _shape(mol):
    atoms = [
        (
            a.GetAtomicNum(),
            a.GetFormalCharge(),
            a.GetIsotope(),
            a.GetTotalNumHs(),
            a.GetNumRadicalElectrons(),
        )
        for a in mol.GetAtoms()
    ]
    bonds = {}
    for b in mol.GetBonds():
        i, j = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
        kind = b.GetBondType()
        bonds[i, j] = str(kind)
        bonds[j, i] = "accept" if kind == BT.DATIVE else str(kind)
    return atoms, bonds


def _check_map(left, right, mapping):
    a, e = left
    b, f = right
    if (
        len(a) != len(b)
        or len(e) != len(f)
        or any(label != b[mapping[i]] for i, label in enumerate(a))
        or any(f.get((mapping[i], mapping[j])) != label for (i, j), label in e.items())
    ):
        raise ArithmeticError("heavy-atom map violates the typed skeleton")


def _read_frames(mol):
    for a in mol.GetAtoms():
        i = a.GetIdx()
        tag = a.GetChiralTag()
        if tag == CT.CHI_UNSPECIFIED:
            continue
        if tag in (CT.CHI_TETRAHEDRAL_CCW, CT.CHI_TETRAHEDRAL_CW):
            ports = [v.GetIdx() for v in a.GetNeighbors()]
            if (
                a.GetAtomicNum() != 6
                or a.GetTotalDegree() != 4
                or len(ports) not in (3, 4)
            ):
                raise ValueError("expected tetrahedral carbon")
            if tag == CT.CHI_TETRAHEDRAL_CW:
                ports[0], ports[1] = ports[1], ports[0]
            yield ("CH" if len(ports) == 3 else "TC"), (i,), tuple(ports)
        else:
            kind = {
                CT.CHI_OCTAHEDRAL: "OH",
                CT.CHI_TRIGONALBIPYRAMIDAL: "TB",
                CT.CHI_SQUAREPLANAR: "SP",
            }.get(tag)
            if kind is None:
                raise ValueError("unrecognized template")
            yield kind, (i,), decode_coordination_frame(a)
    for b in mol.GetBonds():
        if b.GetBondType() != BT.DOUBLE:
            continue
        if b.GetStereo() not in GEOMETRY:
            raise ValueError("missing double-bond relation")
        sides = []
        for atom, ref in zip(
            (b.GetBeginAtom(), b.GetEndAtom()), b.GetStereoAtoms(), strict=True
        ):
            ports = [
                x.GetIdx()
                for x in atom.GetNeighbors()
                if x.GetIdx() != b.GetOtherAtomIdx(atom.GetIdx())
            ]
            if len(ports) != 2 or ref not in ports:
                raise ValueError("expected two explicit carriers on each end")
            if ref != ports[0]:
                ports.reverse()
            sides.extend(ports)
        if b.GetStereo() in (Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE):
            sides[:2] = sides[1::-1]
        yield "DB", (b.GetBeginAtomIdx(), b.GetEndAtomIdx()), tuple(sides)


def _chart(frame):
    k, c, p = frame
    if k == "DB":
        return "DB", c + p
    if k in ("CH", "TC"):
        return "TH", p + ((-1,) if k == "CH" else ())
    return k, p


def _transport(frames, targets, mapping):
    by_site = {
        frozenset(c): (i, k, _relative_ports(*_chart((k, c, p))))
        for i, (k, c, p) in enumerate(targets, 1)
    }
    signed = []
    for frame in frames:
        k, c, _ = frame
        target = by_site.get(frozenset(mapping[j] for j in c))
        if target is None or k != target[1]:
            raise ArithmeticError("uncoloured symmetry displaced a measured site")
        image = tuple(mapping[j] if j != -1 else -1 for j in _chart(frame)[1])
        if image not in target[2]:
            raise ArithmeticError("uncoloured symmetry violates the template")
        signed.append((-1 if target[2][image] else 1) * target[0])
    return tuple(signed)


def _parse(text):
    # Stated local tags, even if an ordinary perception pass calls them
    # redundant. Bond carrier directions are read before any CIP assignment.
    if not text or not text.isascii() or any(c.isspace() for c in text) or "|" in text:
        raise ValueError("expected one SMILES in the writer's domain")
    mol = Chem.MolFromSmiles(text, sanitize=False)
    if mol is None:
        raise ValueError("invalid SMILES")
    mol.UpdatePropertyCache(strict=True)
    # RDKit can infer a relation from one carrier per end even when a
    # second directed bond contradicts it. Read both outwards first.
    for axis in mol.GetBonds():
        if axis.GetBondType() != BT.DOUBLE:
            continue
        for end in (axis.GetBeginAtom(), axis.GetEndAtom()):
            directions = []
            for bond in end.GetBonds():
                direction = bond.GetBondDir()
                if direction in (Chem.BondDir.ENDUPRIGHT, Chem.BondDir.ENDDOWNRIGHT):
                    directions.append(
                        (direction == Chem.BondDir.ENDUPRIGHT)
                        ^ (end.GetIdx() == bond.GetEndAtomIdx())
                    )
            if len(set(directions)) != len(directions):
                raise ValueError("contradictory double-bond directions")
    Chem.SetBondStereoFromDirections(mol)
    frames = list(_read_frames(mol))
    if not frames or text.replace("@@", "@").count("@") != sum(
        k != "DB" for k, _, _ in frames
    ):
        raise ValueError("missing or discarded tags")
    return mol, frames


def _recover(mol, frames, limit):
    shape = _shape(mol)
    graph = igraph.Graph(
        n=mol.GetNumAtoms(),
        edges=[(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in mol.GetBonds()],
    )
    if not graph.is_connected() or graph.bridges():
        raise ArithmeticError("expected a connected bridgeless realization")
    gens = []
    for perm in graph.automorphism_group(sh="fl"):
        _check_map(shape, shape, perm)
        gens.append(_transport(frames, frames, perm))
    rows = expand(len(frames), gens, limit)
    return {
        "heavy_atoms": graph.vcount(),
        "cycle_rank": graph.ecount() - graph.vcount() + 1,
        "quaternary_carbons": sum(
            a.GetAtomicNum() == 6 and a.GetDegree() == 4 for a in mol.GetAtoms()
        ),
        "maximum_degree": max(graph.degree()),
        "uncoloured_group_order": graph.count_automorphisms(),
        "signed_group_order": len(rows),
    }, rows


def read(text, limit=256):
    """Extract the action up to numbering. Reject a skeleton with extra bare symmetries."""
    mol, frames = _parse(text)
    report, rows = _recover(mol, frames, limit)
    return {**report, "sites": [k for k, _, _ in frames], "elements": sorted(rows)}


def serialize(group, build):
    params = Chem.SmilesWriteParams()
    params.canonical = False
    params.cleanStereo = False
    params.doIsomericSmiles = True
    text = Chem.MolToSmiles(build.mol, params)
    mol, parsed = _parse(text)
    # Check the proposed traversal against atoms, directed bonds and every
    # local order. A mere permutation of site indices is not a certificate.
    traversal = json.loads(build.mol.GetProp("_smilesAtomOutputOrder"))
    if sorted(traversal) != list(range(mol.GetNumAtoms())):
        raise ArithmeticError("invalid writer permutation")
    mapping = {a: i for i, a in enumerate(traversal)}
    _check_map(_shape(build.mol), _shape(mol), mapping)
    frames = [
        (k, c, tuple(p)) for k, (c, p) in zip(group.sites, build.frames, strict=True)
    ]
    indices = _transport(frames, parsed, mapping)
    if sorted(indices) != list(range(1, len(parsed) + 1)):
        raise ArithmeticError("serialization changed a hand or site")
    ordered = [parsed[i - 1] for i in indices]
    report, rows = _recover(mol, ordered, len(group.rows))
    if sorted(rows) != sorted(group.rows) or report["uncoloured_group_order"] != len(
        group.rows
    ):
        raise ArithmeticError("realized a different group")
    return report, text, indices


def realize(group, *, independent=False):
    build = construct(group, independent=independent)
    report, text, indices = serialize(group, build)
    predicted = group.report()
    if set(group.sites) == {"CH"}:
        if report["maximum_degree"] != predicted["minimum_heavy_degree_cap"]:
            raise ArithmeticError("heavy degree bound not attained")
        minimum = predicted["minimum_quaternary_carbons"]
        if (
            not independent
            and minimum is not None
            and report["quaternary_carbons"] != minimum
        ):
            raise ArithmeticError("unexpected quaternary count")
    return report, text, indices


def export(group, folder, *, independent=False):
    report, text, indices = realize(group, independent=independent)
    folder.mkdir(parents=True)
    (folder / "record.smi").write_text(text + "\n", encoding="ascii")
    (folder / "site-order.json").write_text(
        json.dumps(indices) + "\n", encoding="ascii"
    )
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    parser.add_argument("--limit", type=int, default=256)
    args = parser.parse_args()
    try:
        print(
            json.dumps(
                read(args.record.read_text(encoding="ascii").strip(), args.limit),
                indent=2,
            )
        )
    except (OSError, RuntimeError, ValueError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
