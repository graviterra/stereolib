"""Make and read a meso dicyclohexadecyl scaffold threaded through one end."""

from itertools import product
from math import cos, pi, sin

from alkene_ring_linking import SingularProjection, crossing_sum, embedded
from rdkit import Chem
from rdkit.Chem import AllChem, rdCIPLabeler


def seed():
    """Symmetric planar host rings; one vertical guest ring on the negative-x end."""
    n, r = 16, 3.9
    mol = Chem.RWMol()
    pts = []

    def atom(z, xyz):
        pts.append(xyz)
        return mol.AddAtom(Chem.Atom(z))

    def bond(i, j):
        mol.AddBond(i, j, Chem.BondType.SINGLE)

    def cycle(points):
        ids = [atom(6, xyz) for xyz in points]
        for k, i in enumerate(ids):
            bond(ids[k - 1], i)
        return ids

    centers = []
    for s in [-1, 1]:
        ring = cycle(
            [
                (
                    s * (1.4 + r - r * cos(2 * pi * i / n)),
                    1.36 + r * sin(2 * pi * i / n),
                    0,
                )
                for i in range(n)
            ]
        )
        c = atom(6, (s * 0.76, 0, 0))
        centers.append(c)
        bond(ring[0], c)
        bond(c, atom(9, (s * 1.26, -0.63, 1.10)))
    bond(*centers)
    cycle(
        [
            (-(1.4 + 2 * r) + r * cos(2 * pi * i / n), 1.36, r * sin(2 * pi * i / n))
            for i in range(n)
        ]
    )
    out = mol.GetMol()
    Chem.SanitizeMol(out)
    conf = Chem.Conformer(len(pts))
    for i, xyz in enumerate(pts):
        conf.SetAtomPosition(i, xyz)
    out.AddConformer(conf)
    return out


def mirror(mol):
    out = Chem.Mol(mol)
    conf = out.GetConformer()
    for i, (x, y, z) in enumerate(conf.GetPositions()):
        conf.SetAtomPosition(i, (x, y, -z))
    return out


def minimize(mol):
    """MMFF94 includes intermolecular nonbonded forces, then releases every restraint."""
    mol = Chem.AddHs(mol, addCoords=True)
    props = AllChem.MMFFGetMoleculeProperties(mol)
    for force in (20, 3, 0):
        ff = AllChem.MMFFGetMoleculeForceField(
            mol, props, ignoreInterfragInteractions=False
        )
        if force:
            for atom in mol.GetAtoms():
                if atom.GetAtomicNum() != 1:
                    ff.MMFFAddPositionConstraint(atom.GetIdx(), 0.25, force)
        converged = ff.Minimize(maxIts=10000, forceTol=1e-5, energyTol=1e-9) == 0
    if not converged:
        raise ValueError("free MMFF94 minimization failed")
    # A crude planar start can invert a centre early in force-field relaxation.
    # Restore the requested local assignment before the final unrestricted relaxation.
    target = read(seed())
    current = read(mol)
    if current != target:
        conf = mol.GetConformer()
        for hand, link in target:
            if (hand, link) in current:
                continue
            center = mol.GetAtomWithIdx(16 if link else 34)
            (f,) = [v.GetIdx() for v in center.GetNeighbors() if v.GetAtomicNum() == 9]
            (h,) = [v.GetIdx() for v in center.GetNeighbors() if v.GetAtomicNum() == 1]
            positions = conf.GetPositions()
            conf.SetAtomPosition(f, positions[h])
            conf.SetAtomPosition(h, positions[f])
        ff = AllChem.MMFFGetMoleculeForceField(
            mol, props, ignoreInterfragInteractions=False
        )
        if (
            ff.Minimize(maxIts=10000, forceTol=1e-5, energyTol=1e-9) != 0
            or read(mol) != target
        ):
            raise ValueError("could not make requested freely optimized stereo form")
    return mol


def xyz_grid(mol):
    return [
        tuple(round(float(x) * 10000) for x in point)
        for point in mol.GetConformer().GetPositions()
    ]


def read(mol):
    """Return the unordered pairs (constitutional CIP, |linking to isolated cycle|)."""
    if mol.GetNumConformers() != 1 or not mol.GetConformer().Is3D():
        raise ValueError("expected a single three-dimensional conformer")
    if any(a.GetIsotope() or a.GetAtomMapNum() for a in mol.GetAtoms()):
        raise ValueError("expected isotope-free, unnumbered atoms")
    mol = Chem.RemoveHs(mol)
    if Chem.MolToSmiles(mol, isomericSmiles=False) != Chem.MolToSmiles(
        seed(), isomericSmiles=False
    ):
        raise ValueError("unsupported constitution")
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    rings = mol.GetRingInfo().AtomRings()
    if sorted(map(len, rings)) != [16, 16, 16]:
        raise ValueError("expected three sixteen-atom rings")
    (guest,) = [
        ring
        for ring in rings
        if all(mol.GetAtomWithIdx(i).GetDegree() == 2 for i in ring)
    ]
    xyz = xyz_grid(mol)
    embedded(xyz, [(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in mol.GetBonds()])
    result = []
    for ring in rings:
        if ring == guest:
            continue
        centers = [
            a
            for i in ring
            for a in mol.GetAtomWithIdx(i).GetNeighbors()
            if a.GetIdx() not in ring
        ]
        (c,) = centers
        if not c.HasProp("_CIPCode"):
            raise ValueError("missing ordinary tetrahedral assignment")
        vals = set()
        for view in product(range(1, 4), repeat=2):
            try:
                k = crossing_sum(
                    tuple(xyz[i] for i in ring), tuple(xyz[i] for i in guest), view
                )
            except SingularProjection:
                continue
            vals.add(abs(k) // 2)
        if len(vals) != 1:
            raise ValueError("no consistent regular projection")
        result.append((c.GetProp("_CIPCode"), vals.pop()))
    return tuple(sorted(result))


def standard_state(first, second, side):
    """Standard polygon representatives; its local signs and threading site are free."""
    if first not in (-1, 1) or second not in (-1, 1) or side not in (-1, 1):
        raise ValueError("each coordinate sign must be ±1")
    mol = seed()
    conf = mol.GetConformer()
    p = conf.GetPositions()
    for i, sign in [(17, first), (35, second)]:
        x, y, z = p[i]
        conf.SetAtomPosition(i, (x, y, sign * z))
    if side == 1:
        for i in range(36, 52):
            x, y, z = p[i]
            conf.SetAtomPosition(i, (-x, y, z))
    return mol
