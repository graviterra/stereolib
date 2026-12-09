"""Check polygonal topology, mirror signs, 13C assignments and the quantum geometries."""
import gzip
import re
from itertools import product
from pathlib import Path
from random import Random
from collections import Counter
from hashlib import sha256
import sys

import numpy as np
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdDetermineBonds, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import crossing_sum, embedded, intersects, read, rings, same_side

DATA = ROOT / "docs/papers/data/alkene-linked-rings"
RNG = Random(1977)


def solid_angle_link(p, q):
    """Gauss map of each edge pair as two spherical triangles, independent of planar crossing count."""
    def area(u, v, w):
        # This scalar triple product and denominator give oriented spherical area.
        return 2*np.arctan2(np.dot(u, np.cross(v, w)), 1+u@v+v@w+w@u)
    diffs = p[:, None, :] - q[None, :, :]
    diffs /= np.linalg.norm(diffs, axis=2)[:, :, None]
    total = 0.
    for i in range(len(p)):
        for j in range(len(q)):
            a, b, c, d = (diffs[ii % len(p), jj % len(q)] for ii, jj in
                          ((i, j), (i, j+1), (i+1, j+1), (i+1, j)))
            total += area(a, b, c) + area(a, c, d)
    return total/(4*np.pi)


def check_wbo(mol, orders, extra_contact=None):
    """Require all and only declared bonds, with an optional measured nonbond contact.

    The opt-in tuple contains zero-based atom indices, printed WBO and full-XYZ
    distance in angstroms. It never excuses a missing bond or a connectivity change.
    """
    bonds = {tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in mol.GetBonds()}
    extras = set()
    if extra_contact is not None:
        i, j, wbo, distance = extra_contact
        assert i < j and (i, j) not in bonds and (i, j) in orders
        coords = mol.GetConformer()
        assert abs(orders[i, j] - wbo) < 1e-8
        assert abs((coords.GetAtomPosition(i) - coords.GetAtomPosition(j)).Length() - distance) < 1e-7
        extras.add((i, j))
    assert bonds | extras == set(orders)
    for b in mol.GetBonds():
        if b.GetBondType() == Chem.BondType.DOUBLE:
            assert orders[tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx())))] > 1.65


def quantum(path, *, extra_contact=None, nonpositive_modes=(), reported_imaginary=0):
    """Replay an optimization and Hessian. By default require strictly positive internal modes.

    A non-minimum fixture must explicitly pin the index and frequency of every
    nonpositive internal mode as well as xTB's thermochemistry-table count.
    """
    mol = Chem.SDMolSupplier(str(path), removeHs=False)[0]
    xyz = Chem.MolFromXYZFile(str(path.with_suffix(".xyz")))
    assert [a.GetSymbol() for a in mol.GetAtoms()] == [a.GetSymbol() for a in xyz.GetAtoms()]
    assert np.max(np.abs(mol.GetConformer().GetPositions()-xyz.GetConformer().GetPositions())) < 5.01e-5
    mol.RemoveAllConformers()
    mol.AddConformer(xyz.GetConformer())
    rdDetermineBonds.DetermineConnectivity(xyz)
    def bonds(m):
        return {tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in m.GetBonds()}
    assert bonds(mol) == bonds(xyz)
    orders = {tuple(sorted((int(i)-1, int(j)-1))): float(w) for i, j, w in
              (line.split() for line in path.with_suffix(".wbo").read_text().splitlines())}
    check_wbo(mol, orders, extra_contact)
    rows = [line.split() for line in path.with_suffix(".vibspectrum").read_text().splitlines()
            if line.split() and line.split()[0].isdigit()]
    external = [line for line in rows if line[-1] == "-"]
    assert len(rows) == 3*mol.GetNumAtoms() and len(external) == 6
    assert all(abs(float(line[1])) < 0.02 for line in external)
    internal = [(int(row[0]), float(row[2])) for row in rows if row[-1] != "-"]
    assert all(np.isfinite(freq) for _, freq in internal)
    measured = tuple((i, freq) for i, freq in internal if freq <= 0)
    assert measured == nonpositive_modes
    assert 0 <= reported_imaginary <= len(nonpositive_modes)
    xyz_header = path.with_suffix(".xyz").read_text().splitlines()[1].split()
    energy, gradient = float(xyz_header[1]), float(xyz_header[3])
    assert gradient < 0.0008
    logs = [gzip.decompress(path.with_suffix(ext).read_bytes()).decode() for ext in (".opt.log.gz", ".hess.log.gz")]
    assert "GEOMETRY OPTIMIZATION CONVERGED" in logs[0] and all("normal termination of xtb" in log for log in logs)
    for log in logs:
        value = float(re.findall(r"\| TOTAL ENERGY\s+(-?[\d.]+) Eh", log)[-1])
        assert abs(value-energy) < 2e-7
    assert re.search(rf"# imaginary freq\.\s+{reported_imaginary}\s", logs[1])
    if nonpositive_modes:
        # xTB lists another count for writing distorted structures, with its own cutoff.
        # A negative mode may appear here even when thermochemistry reports zero.
        cutoff = re.search(r"imag cut-off \(cm-1\)\s*:\s*(\d+\.\d+)", logs[1])
        significant = sum(f < -5.0 for _, f in nonpositive_modes)
        if significant:
            assert cutoff and float(cutoff.group(1)) == 5.
            assert re.search(rf"found\s+{significant}\s+significant imaginary frequenc", logs[1])
    eig = [float(x) for row in logs[1].splitlines() if row.startswith("eigval :") for x in row.split()[2:]]
    assert eig == 2 * [float(row[1]) if row[-1] == "-" else float(row[2]) for row in rows]
    return mol


def mirror(mol):
    m = Chem.Mol(mol)
    c = m.GetConformer()
    for i, (x, y, z) in enumerate(c.GetPositions()):
        c.SetAtomPosition(i, (-x, y, z))
    Chem.RemoveStereochemistry(m)
    Chem.AssignStereochemistryFrom3D(m)
    return m


def check_labels(m, p, q, link, joint, same):
    counts = Counter()
    for i, j in product(range(1, len(p)), range(1, len(q))):
        tracer = Chem.Mol(m)
        tracer.GetAtomWithIdx(p[i]).SetIsotope(13)
        tracer.GetAtomWithIdx(q[j]).SetIsotope(13)
        Chem.RemoveStereochemistry(tracer)
        Chem.AssignStereochemistryFrom3D(tracer)
        rdCIPLabeler.AssignCIPLabels(tracer)
        b = tracer.GetBondBetweenAtoms(p[0], q[0])
        code = b.GetProp("_CIPCode") if b.HasProp("_CIPCode") else None
        if 2*i == len(p) or 2*j == len(q):
            assert code is None
        else:
            flip = (2*i > len(p)) ^ (2*j > len(q))
            assert code == ("Z" if same ^ flip else "E")
            priority_link = -link if flip else link
            assert joint == (priority_link if code == "Z" else -priority_link)
        counts[code] += 1
    return counts


def identifiers(m):
    rdCIPLabeler.AssignCIPLabels(m)
    assert all(not b.HasProp("_CIPCode") for b in m.GetBonds())
    return Chem.MolToSmiles(Chem.RemoveHs(m)), Chem.MolToInchi(m)


def check_parent(n):
    ids = []
    for typ in ("linked", "free"):
        path = DATA / f"{typ}-{n}.sdf"
        m = quantum(path)
        want = read(m)
        assert read(Chem.SDMolSupplier(str(path), removeHs=False)[0]) == want
        assert want.ring_sizes == (n, n) and abs(want.signed_link) == (typ == "linked")
        assert rdMolDescriptors.CalcMolFormula(m) == f"C{2*n}H{4*n-4}"
        p, q = rings(m)
        pos = m.GetConformer().GetPositions()
        L, R = pos[list(p)], pos[list(q)]
        gauss = solid_angle_link(L, R)
        lk = round(gauss)
        assert abs(gauss-lk) < 1e-9
        # Numerical projection of just the two outgoing carriers (independent of the integer reader).
        axis = R[0] - L[0]
        v = L[1]-L[0]; w = R[1]-R[0]
        same = (v - axis*(v@axis)/(axis@axis)) @ w > 0
        def projected(v):
            u = v - axis*(v@axis)/(axis@axis)
            return u/np.linalg.norm(u)
        cosines = [abs(projected(a-L[0]) @ projected(b-R[0])) for a, b in
                   product((L[1], L[-1]), (R[1], R[-1]))]
        assert min(cosines) > 0.22
        assert want.signed_link == (lk if same else -lk)
        if typ == "free":
            # Zero linking number alone does not show that rings can separate.
            # Exhibit one plane strictly separating every vertex of the cycles.
            assert separating_direction(L, R)
        for projection in ((1, 2), (3, -7), (-2, 5), (0, 0)):
            def grid(r):
                return tuple(tuple(round(1e7*x) for x in row) for row in r)
            assert crossing_sum(grid(L), grid(R), projection) == 2*lk
        for _ in range(8):
            order = list(range(m.GetNumAtoms()))
            RNG.shuffle(order)
            assert read(Chem.RenumberAtoms(m, order)) == want
        other = mirror(m)
        assert read(other).signed_link == -want.signed_link
        assert identifiers(m) == identifiers(other)
        ids.append(identifiers(m))
        counts = check_labels(m, p, q, lk, want.signed_link, same)
        assert counts["E"] == counts["Z"] == (n-2)**2//2 and counts[None] == 2*n-3
        print(path.stem, want.signed_link, f"{sum(counts.values())} isotope placements")
    assert ids[0] == ids[1]


def separating_direction(p, q):
    for direction in (q.mean(0)-p.mean(0), q[0]-p[0], *[b-a for a in p for b in q]):
        if min(q@direction)-max(p@direction) > 1e-6:
            return True
    return False


def check_ketones(n):
    m = quantum(DATA / f"linked-ketones-{n}.sdf")
    assert rdMolDescriptors.CalcMolFormula(m) == f"C{2*n}H{4*n-4}O2"
    frags = Chem.GetMolFrags(m)
    assert len(frags) == 2
    xyz = m.GetConformer().GetPositions()
    # Preserve the carbon correspondence from the parent. Select one 13C next
    # to each alkene end so that the two labelled arms are on the same side.
    parent = Chem.SDMolSupplier(str(DATA / f"linked-{n}.sdf"), removeHs=False)[0]
    l, r = rings(parent)
    start_l, start_r = l[0], r[0]
    labels = [l[1], r[1]]
    tracer = Chem.Mol(parent)
    for i in labels:
        tracer.GetAtomWithIdx(i).SetIsotope(13)
    Chem.RemoveStereochemistry(tracer)
    Chem.AssignStereochemistryFrom3D(tracer)
    rdCIPLabeler.AssignCIPLabels(tracer)
    if tracer.GetBondBetweenAtoms(start_l, start_r).GetProp("_CIPCode") == "E":
        labels[1] = r[-1]
    for i in labels:
        m.GetAtomWithIdx(i).SetIsotope(13)
    z_parent = Chem.Mol(parent)
    for i in labels:
        z_parent.GetAtomWithIdx(i).SetIsotope(13)
    for partner in (z_parent, mirror(z_parent)):
        Chem.RemoveStereochemistry(partner)
        Chem.AssignStereochemistryFrom3D(partner)
        rdCIPLabeler.AssignCIPLabels(partner)
        assert partner.GetBondBetweenAtoms(start_l, start_r).GetProp("_CIPCode") == "Z"
    assert Chem.MolToInchi(z_parent) == Chem.MolToInchi(mirror(z_parent))
    paths = []
    for frag in frags:
        oxy, = [m.GetAtomWithIdx(i) for i in frag if m.GetAtomWithIdx(i).GetAtomicNum() == 8]
        b, = oxy.GetBonds()
        assert b.GetBondType() == Chem.BondType.DOUBLE
        start = oxy.GetNeighbors()[0].GetIdx()
        assert start in (start_l, start_r)
        path = [start]
        while True:
            ns = [a.GetIdx() for a in m.GetAtomWithIdx(path[-1]).GetNeighbors() if a.GetAtomicNum() == 6]
            assert len(ns) == 2
            if len(path) == 1:
                selected, = [i for i in ns if m.GetAtomWithIdx(i).GetIsotope() == 13]
                path.append(selected)
            else:
                nxt, = set(ns)-{path[-2]}
                if nxt == start:
                    break
                assert nxt not in path
                path.append(nxt)
        assert len(path) == n
        source = l if start == start_l else r
        assert tuple(path) in (source, (source[0], *source[:0:-1]))
        paths.append(xyz[path])
    assert abs(solid_angle_link(*paths)-read(parent).signed_link) < 1e-9
    assert abs(solid_angle_link(*(r*[-1, 1, 1] for r in paths))+read(parent).signed_link) < 1e-9
    print(f"two cycloalkanones, {n} carbons per ring, |link| = 1")


def check_refusals():
    def refuses(f):
        try:
            f()
        except ValueError:
            return
        raise AssertionError("an invalid geometry or molecular graph was accepted")

    refuses(lambda: read(Chem.MolFromSmiles("C1CCC(=C2CCCCC2)CC1")))
    refuses(lambda: rings(Chem.MolFromSmiles("C1=CCCCCCC1")))
    refuses(lambda: rings(Chem.MolFromSmiles("C1CCC(=C2CCCCC2)CC1.C")))
    refuses(lambda: embedded([(0,0,0), (2,0,0), (1,-1,0), (1,1,0)], [(0,1),(2,3)]))
    refuses(lambda: same_side([(0,0,0), (-1,1,0), (-1,-1,0), (1,0,0), (2,0,1), (2,0,-1)],
                              (0,1,2), (3,4,5)))


if __name__ == "__main__":
    assert intersects((0,0,0), (2,0,0), (1,-1,0), (1,1,0))
    assert not intersects((0,0,0), (2,0,0), (1,-1,1), (1,1,1))
    for row in (DATA / "SHA256SUMS").read_text().splitlines():
        digest, name = row.split()
        assert sha256((DATA / name).read_bytes()).hexdigest() == digest
    check_refusals()
    print("RDKit", rdBase.rdkitVersion)
    for n in (12, 16, 20, 24):
        check_parent(n)
    for n in (12, 16):
        check_ketones(n)
