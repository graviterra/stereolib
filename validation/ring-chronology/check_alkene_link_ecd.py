"""Replay mirror ECD spectra, same-link conformers and the continuous sign-reversal geometry."""
from decimal import Decimal
import gzip
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import re
import sys

from rdkit import Chem
from rdkit.Chem import rdDetermineBonds, rdMolTransforms

from alkene_link_mirror_path import dot, read_sdf, separate_incident, separate_nonincident, sub

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_link_ecd import first_bright, read_spectrum
from alkene_ring_linking import read

DATA = ROOT / "docs/papers/data/alkene-link-ecd"
PARENTS = DATA.with_name("alkene-linked-rings")
SEEDS = (71, 75, 127, 154, 220, 221, 222, 223, 224, 225, 228, 229, 231, 232, 233,
         234, 236, 237, 238, 239, 240, 241)
CONSTRAINED = (-40, -30, -20, -10, 10)
RELAX = (-50, -30, 30, 50)


def xyz(path):
    lines = path.read_text().splitlines()
    rows = [line.split() for line in lines[2:]]
    assert int(lines[0]) == len(rows)
    return [(element, tuple(map(Decimal, pos))) for element, *pos in rows]


def logs(path, stem):
    return gzip.decompress((path / (stem + ".log.gz")).read_bytes()).decode()


def energy(log):
    return float(re.findall(r"\| TOTAL ENERGY\s+(-?[\d.]+) Eh", log)[-1])


def bonds(mol):
    return {tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in mol.GetBonds()}


def compare_geometry(case, parent):
    mol = Chem.SDMolSupplier(str(PARENTS / (parent + ".sdf")), removeHs=False)[0]
    model = Chem.MolFromXYZFile(str(case / "geom.xyz"))
    assert [a.GetSymbol() for a in model.GetAtoms()] == [a.GetSymbol() for a in mol.GetAtoms()]
    mol.RemoveAllConformers()
    mol.AddConformer(model.GetConformer())
    rdDetermineBonds.DetermineConnectivity(model)
    assert bonds(model) == bonds(mol)
    if (case / "sp.wbo").exists():
        entries = {tuple(sorted((int(i)-1, int(j)-1))): float(v) for i, j, v in
                   (row.split() for row in (case / "sp.wbo").read_text().splitlines())}
        assert entries.keys() == bonds(mol) and entries[(0, 36)] > 1.8
        opt, sp = logs(case, "opt"), logs(case, "sp")
        assert "GEOMETRY OPTIMIZATION CONVERGED" in opt
        assert all("normal termination of xtb" in log for log in (opt, sp))
        header_energy = float((case / "geom.xyz").read_text().splitlines()[1].split()[1])
        assert abs(energy(opt) - header_energy) < 3e-7
        if not (case / "constraint.inp").exists():
            assert abs(energy(sp) - header_energy) < 3e-7
    return mol


def verify_log(case, rows):
    log = logs(case, "spectrum")
    assert "SCC done." in logs(case, "gs") and "sTDA done." in log and "Version 1.6.1" in log
    assert re.search(rf"\b{len(rows)} roots found,", log)
    assert "spectral range up to (eV)     :    10." in log
    positions = re.findall(r"^\s*([CH])\s+(\d+)\s+([-\d.]+)\s+([-\d.]+)\s+([-\d.]+)\s+[\d.]+\s*$",
                           log.split("M O / A O    I N P U T", 1)[1].split("spherical AO basis", 1)[0], re.M)
    for i, ((element, coordinates), (symbol, idx, *pos)) in enumerate(
            zip(xyz(case / "geom.xyz"), positions, strict=True), 1):
        assert element == symbol and int(idx) == i
        assert max(abs(float(a) - float(b) * .52917726) for a, b in zip(coordinates, pos)) < 2e-7
    lines = log.split("Rv(corr)", 1)[1].strip().splitlines()
    for root, line in zip(rows, lines):
        state, ev, _, oscillator, rotatory = line.split()[:5]
        assert int(state) == root.state and abs(float(ev) - root.energy_ev) < .00051
        assert abs(float(oscillator) - root.f_length) < .000051
        assert abs(float(rotatory) - root.r_velocity_corrected) < .000051
    assert len(lines) >= len(rows)


def certify_path(a, b):
    """Whole affine interpolation, including carrier matching. Inputs are exact XYZ decimals."""
    _, edges, (left, right) = read_sdf(PARENTS / "linked-24.sdf")
    frames = []
    for geom in (a, b):
        scaled = [tuple(Decimal(10)**14 * v for v in p) for e, p in geom if e == "C"]
        assert all(v == int(v) for p in scaled for v in p)
        frames.append([tuple(map(int, p)) for p in scaled])
    for e, f in combinations(edges, 2):
        common = set(e) & set(f)
        if common:
            h, = common
            ids = (h, next(i for i in e if i != h), next(i for i in f if i != h))
            check = separate_incident
        else:
            ids = e + f
            check = separate_nonincident
        assert check(*[[frame[i] for i in ids] for frame in frames]), (e, f)
    signs = []
    for i, j in product((left[1], left[-1]), (right[1], right[-1])):
        values = []
        # F is separately linear in u, v, a, b. At time t each vector
        # interpolates its endpoints. F(t) is a convex sum of these 16 values.
        for x, y, z, w in product(frames, repeat=4):
            u, v = sub(x[i], x[left[0]]), sub(y[j], y[right[0]])
            a, b_axis = sub(z[right[0]], z[left[0]]), sub(w[right[0]], w[left[0]])
            values.append(dot(u, v)*dot(a, b_axis) - dot(u, a)*dot(v, b_axis))
        assert min(values) > 0 or max(values) < 0
        signs.append(values[0] > 0)
    assert signs == [signs[0], not signs[0], not signs[0], signs[0]]
    return len(edges)*(len(edges)-1)//2


def main():
    hashes = dict(line.split("  ", 1)[::-1] for line in (DATA / "SHA256SUMS").read_text().splitlines())
    files = {str(p.relative_to(DATA)) for p in DATA.rglob("*") if p.is_file() and p.name != "SHA256SUMS"}
    assert set(hashes) == files
    assert all(sha256((DATA / name).read_bytes()).hexdigest() == h for name, h in hashes.items())
    cases = {p.name for p in DATA.iterdir() if p.is_dir()}
    original = {f"{kind}-{n}" for kind in ("linked", "free") for n in (12, 16, 20, 24)}
    constrained = {f"constrained_{k}" for k in CONSTRAINED}
    sampled = {f"conf-{k}" for k in SEEDS} | {f"relax_{k}" for k in RELAX}
    interpolated = {f"path-{k}" for k in (2500, 5000, 6250, 7200, 7300, 7370, 7390, 7410, 7500)}
    assert cases == (original | {s + "-mirror" for s in original} | sampled | constrained |
                     interpolated | {"ethylene"})
    spectra = {case: read_spectrum(DATA / case / "tda.dat") for case in cases}
    for case in cases:
        verify_log(DATA / case, spectra[case])
    zero = spectra["ethylene"]
    assert all(z == 0 for _, (_, _, z) in xyz(DATA / "ethylene/geom.xyz"))
    assert all(max(abs(r.r_length), abs(r.r_velocity_corrected)) < .0002 for r in zero)
    pairs = 0
    for case in original:
        src = xyz(PARENTS / (case + ".xyz"))
        assert xyz(DATA / case / "geom.xyz") == src
        mirror = case + "-mirror"
        assert xyz(DATA / mirror / "geom.xyz") == [(e, (-x, y, z)) for e, (x, y, z) in src]
        sign = 0 if case.startswith("free") else (1 if case == "linked-12" else -1)
        assert read(compare_geometry(DATA / case, case)).signed_link == sign
        assert read(compare_geometry(DATA / mirror, case)).signed_link == -sign
        for a, b in zip(spectra[case], spectra[mirror], strict=True):
            assert (a.state, a.energy_ev, a.f_length, a.f_velocity) == (b.state, b.energy_ev, b.f_length, b.f_velocity)
            assert (a.r_length, a.r_velocity_corrected) == (-b.r_length, -b.r_velocity_corrected)
            pairs += 1
        bright = first_bright(spectra[case])
        assert bright and abs(bright.r_velocity_corrected) > 1
        if sign:
            assert min(sign * bright.r_length, sign * bright.r_velocity_corrected) > 40
    for case in sampled | constrained | interpolated:
        mol = compare_geometry(DATA / case, "linked-24")
        assert read(mol).signed_link == -1
        r = first_bright(spectra[case])
        assert r
        if case in sampled:
            assert max(r.r_length, r.r_velocity_corrected) < -10
        elif case in constrained:
            angle = rdMolTransforms.GetDihedralDeg(mol.GetConformer(), 1, 0, 36, 35)
            target = float((DATA / case / "constraint.inp").read_text().split("2,1,37,36,")[1].split()[0])
            assert abs((angle-target+180) % 360-180) < 3
    r = spectra["constrained_-40"][0]
    assert r.f_length > .4 and r.r_velocity_corrected > 29 and r.r_length > 46
    ref = float((PARENTS / "linked-24.xyz").read_text().splitlines()[1].split()[1])
    assert 10.2 < (energy(logs(DATA / "constrained_-40", "sp")) - ref)*627.5095 < 10.4
    a, b = (xyz(DATA / k / "geom.xyz") for k in ("linked-24", "constrained_-40"))
    assert certify_path(a, b) == 1176
    for case in interpolated:
        t = Decimal(case.split("-")[1]) / 10000
        target = [(e, tuple((1-t)*c + t*d for c, d in zip(u, v, strict=True)))
                  for (e, u), (_, v) in zip(a, b, strict=True)]
        assert xyz(DATA / case / "geom.xyz") == target
        first, second = spectra[case][:2]
        assert first.state == 1 and first.f_length > .25 and second.energy_ev-first.energy_ev > .7
    assert spectra["path-7200"][0].r_length < 0 < spectra["path-7300"][0].r_length
    assert -.082 < spectra["path-7410"][0].r_velocity_corrected < 0 < spectra["path-7500"][0].r_velocity_corrected
    minimum = DATA / "conf-234"
    hess = logs(minimum, "hess")
    assert "normal termination of xtb" in hess and re.search(r"# imaginary freq\.\s+0\s", hess)
    assert abs(energy(hess)-energy(logs(minimum, "sp"))) < 3e-7
    assert all(energy(hess) <= energy(logs(DATA / name, "sp")) + 3e-7 for name in sampled)
    modes = [ln.split() for ln in (minimum / "vibspectrum").read_text().splitlines()
             if ln.split() and ln.split()[0].isdigit()]
    external = [row for row in modes if row[-1] == "-"]
    assert len(modes) == 420 and len(external) == 6 and all(abs(float(row[1])) < .02 for row in external)
    assert min(float(row[2]) for row in modes if row[-1] != "-") == 17.78
    assert 3.49 < (ref-energy(hess))*627.5095 < 3.51
    assert pairs == 469
    print(f"{len(cases)} spectra, {pairs} mirror-paired transitions, {len(SEEDS)} perturbation seeds, "
          "5 constrained endpoints, and all 1176 bond-pair certificates verified")


if __name__ == "__main__":
    main()
