"""Check same-link optical reversals, exact interval bounds and harmonic evidence."""
from decimal import Decimal
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import sys

from rdkit import Chem
from rdkit.Chem import rdDetermineBonds

from alkene_link_mirror_path import dot, read_sdf, sub
from check_alkene_link_ecd import bonds, certify_path, energy, xyz
from check_whitehead_cleavage_embedding import verify

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_link_ecd import first_bright, read_spectrum
from alkene_ring_linking import read as alkene
from linked_diol_stereo import read as diol
from ring_link_diagram import canonical, closed_braid, exact_diagram, molecular_polygons

DATA = ROOT / "docs/papers/data/alkene-link-ecd-minima"
OPTICS = DATA.with_name("alkene-link-ecd")
TYPES = DATA.with_name("alkene-link-types")
Q = Fraction
SEEDS = (*range(301, 325), *range(401, 413))
HESS = {301, 303, 312, 318, 323, 409, 410, 411}


def log(d, name):
    return gzip.decompress((d / (name + ".log.gz")).read_bytes()).decode()


def band_lower_bound(rows, attribute, sign, energy_range=(Q(732, 100), Q(740, 100)),
                     width_range=(Q(15, 100), Q(40, 100))):
    """Exact lower bound for a signed sum of peak-normalized Gaussian sticks.

    The rounded DATXY decimals are the input. Powers of two are bounded by
    adjacent integer powers using monotonicity, avoiding floating evaluation.
    """
    e0, e1 = energy_range
    w0, w1 = width_range
    assert 0 < w0 <= w1 and e0 <= e1 and sign in (-1, 1)
    lo = Q()
    for row in rows:
        e = Q(str(row.energy_ev))
        coefficient = sign * Q(str(getattr(row, attribute)))
        if coefficient >= 0:
            upper = 4 * (max(abs(e-e0), abs(e-e1)) / w0)**2
            k = -(-upper.numerator // upper.denominator)
        else:
            lower = 4 * (max(Q(), e0-e, e-e1) / w1)**2
            k = lower.numerator // lower.denominator
        lo += coefficient * Q(1, 2**k)
    return lo


def mol_at(sdf, path):
    mol = Chem.SDMolSupplier(str(sdf), removeHs=False)[0]
    coords = Chem.MolFromXYZFile(str(path))
    assert [a.GetSymbol() for a in coords.GetAtoms()] == [a.GetSymbol() for a in mol.GetAtoms()]
    mol.RemoveAllConformers()
    mol.AddConformer(coords.GetConformer())
    rdDetermineBonds.DetermineConnectivity(coords)
    assert bonds(coords) == bonds(mol)
    return mol


def carbon_integers(path):
    values = [tuple(Decimal(10)**14 * x for x in coords) for e, coords in xyz(path) if e == "C"]
    assert all(x == int(x) for row in values for x in row)
    return [tuple(map(int, row)) for row in values]


def aligned(a, b, quat):
    """Exact proper rotation of b followed by matching the two carbon centroids."""
    w, x, y, z = quat
    mat = ((w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)),
           (2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)),
           (2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z))
    den = sum(v*v for v in quat)
    assert den > 0 and len(a) == len(b)
    sa, sb = (tuple(map(sum, zip(*points, strict=True))) for points in (a, b))
    n = len(a)
    before = [tuple(n*den*v for v in p) for p in a]
    after = [tuple(sum(m*(n*c-s) for m, c, s in zip(row, pt, sb, strict=True))+den*t
                   for row, t in zip(mat, sa, strict=True)) for pt in b]
    return before, after


def carbon_path(a, b):
    _, edges, (left, right) = read_sdf(TYPES / "hopf-min-32.sdf")
    assert verify(a, b, edges) == 2080
    signs = []
    for i, j in product((left[1], left[-1]), (right[1], right[-1])):
        values = []
        for x, y, z, w in product((a, b), repeat=4):
            u, v = sub(x[i], x[left[0]]), sub(y[j], y[right[0]])
            axis, other = sub(z[right[0]], z[left[0]]), sub(w[right[0]], w[left[0]])
            values.append(dot(u,v)*dot(axis,other)-dot(u,axis)*dot(v,other))
        assert min(values) > 0 or max(values) < 0
        signs.append(values[0] > 0)
    assert signs == [signs[0], not signs[0], not signs[0], signs[0]]


def harmonic(d):
    h = log(d, "hess")
    assert "normal termination of xtb" in h
    assert abs(energy(h)-energy(log(d, "opt"))) < 3e-7
    modes = [row.split() for row in (d / "vibspectrum").read_text().splitlines()
             if row.split() and row.split()[0].isdigit()]
    external = [row for row in modes if row[-1] == "-"]
    assert len(modes) == 3*len(xyz(d / "geom.xyz")) and len(external) == 6
    assert all(abs(float(row[1])) < .02 for row in external)
    return min(float(row[2]) for row in modes if row[-1] != "-")


def check_candidate(d, sdf):
    m = mol_at(sdf, d / "geom.xyz")
    orders = {tuple(sorted((int(i)-1, int(j)-1))): float(w) for i,j,w in
              (l.split() for l in (d / "opt.wbo").read_text().splitlines())}
    assert bonds(m) == orders.keys()
    opt = log(d, "opt")
    assert "GEOMETRY OPTIMIZATION CONVERGED" in opt and "normal termination of xtb" in opt
    assert abs(energy(opt)-float((d / "geom.xyz").read_text().splitlines()[1].split()[1])) < 3e-7
    if "diol" in sdf.name:
        return diol(m).signed_link
    assert orders[(0, 48)] > 1.75
    return alkene(m).signed_link


def check_optical_input(case, roots):
    s = log(case, "spectrum")
    assert "SCC done." in log(case, "gs") and "sTDA done." in s and "Version 1.6.1" in s
    assert re.search(rf"\b{len(roots)} roots found,", s)
    coords = re.findall(r"^\s*([CHO])\s+(\d+)\s+([-\d.]+)\s+([-\d.]+)\s+([-\d.]+)\s+[\d.]+\s*$",
                        s.split("M O / A O    I N P U T",1)[1].split("spherical AO basis",1)[0], re.M)
    for i, ((element, row), (tag, k, *p)) in enumerate(zip(xyz(case / "geom.xyz"), coords, strict=True),1):
        assert element == tag and i == int(k)
        assert max(abs(float(a)-.52917726*float(b)) for a,b in zip(row,p,strict=True)) < 2e-7
    lines = s.split("Rv(corr)",1)[1].strip().splitlines()
    assert len(lines) >= len(roots)
    for root, line in zip(roots, lines):
        state, ev, _, f, r = line.split()[:5]
        assert root.state == int(state) and abs(root.energy_ev-float(ev)) < .00051
        assert abs(root.f_length-float(f)) < .000051 and abs(root.r_velocity_corrected-float(r)) < .000051


def transforms(base, copy, kind):
    a, b = (xyz(d / "geom.xyz") for d in (base, copy))
    if kind == "mirror":
        assert b == [(e, (-x, y, z)) for e, (x,y,z) in a]
    else:
        masses = {"C": Decimal("12.011"), "H": Decimal("1.008")}
        total = sum(masses[e] for e, _ in a)
        center = [sum(masses[e]*p[k] for e,p in a)/total for k in range(3)]
        assert all(e == f and max(abs(x[k]-y[k]-center[k]) for k in range(3)) < Decimal("1e-12")
                   for (e,x),(f,y) in zip(a,b,strict=True))
    roots, other = (read_spectrum(d / "tda.dat") for d in (base,copy))
    assert len(roots) == len(other)
    for r,t in zip(roots,other,strict=True):
        if kind == "mirror":
            assert (r.energy_ev, r.f_length, r.f_velocity) == (t.energy_ev,t.f_length,t.f_velocity)
            assert abs(r.r_length+t.r_length) < .001 and abs(r.r_velocity_corrected+t.r_velocity_corrected) < .001
    # Corrected velocity is practically translation-invariant at the first transition.
    if kind == "center":
        assert abs(roots[0].energy_ev-other[0].energy_ev) < .0002
        assert abs(roots[0].r_velocity_corrected-other[0].r_velocity_corrected) < .001


def main():
    hashes = dict(line.split("  ",1)[::-1] for line in (DATA / "SHA256SUMS").read_text().splitlines())
    assert set(hashes) == {str(p.relative_to(DATA)) for p in DATA.rglob("*") if p.is_file() and p.name != "SHA256SUMS"}
    assert all(sha256((DATA / k).read_bytes()).hexdigest() == h for k,h in hashes.items())
    cases = {p.name: p for p in DATA.iterdir() if p.is_dir()}
    for name,d in cases.items():
        roots = read_spectrum(d / "tda.dat")
        check_optical_input(d, roots)
        for suffix in ("-center","-mirror"):
            if name.endswith(suffix):
                n = name.removesuffix(suffix)
                original = DATA/n if (DATA/n/"geom.xyz").exists() else OPTICS/n
                transforms(original,d,suffix[1:])
    for seed in SEEDS:
        case = DATA/f"hopf-{seed}"
        assert check_candidate(case,TYPES/"hopf-min-32.sdf") == -1
    for mode, expect in (("syn",1), ("anti",-1)):
        for i,j in product(range(3),repeat=2):
            assert check_candidate(DATA/f"{mode}-{i}{j}",TYPES/f"{mode}-diol-16.sdf") == expect
    for name in ("free-32","hopf-32","hopf-min-32","solomon-24","solomon-32","whitehead-32",
                 "whitehead-min-32","whitehead-second-32"):
        assert xyz(DATA/name/"geom.xyz")==xyz(TYPES/(name+".xyz"))
    for tag,sgn in (("linked-24",-1),("conf-234",1)):
        for p in (OPTICS/tag, DATA/(tag+"-center")):
            rows = read_spectrum(p/"tda.dat")
            assert rows[3].f_length>.19
            assert band_lower_bound(rows,"f_length",1)>Q(67,1000)
            assert all(band_lower_bound(rows,key,sgn)>Q(316,100)
                       for key in ("r_length","r_velocity_corrected"))
    assert certify_path(*(xyz(OPTICS/s/"geom.xyz") for s in ("linked-24","conf-234")))==1176
    def frame(s):
        return carbon_integers(DATA/s/"geom.xyz")
    carbon_path(frame("hopf-318"),frame("hopf-min-32"))
    carbon_path(*aligned(frame("hopf-min-32"),frame("hopf-312"),(6314,5514,-5439,384)))
    carbon_path(frame("hopf-312"),frame("hopf-410"))
    # Direct corroborating path, using the graph automorphism that reverses the second ring.
    _,_,(_,right) = read_sdf(TYPES/"hopf-min-32.sdf")
    coords = frame("hopf-303")
    perm = list(range(len(coords)))
    for j, idx in enumerate(right):
        perm[idx] = right[-j]
    carbon_path(*aligned(frame("hopf-318"), [coords[i] for i in perm], (712,-803,9874,-1166)))
    for seed, sign, view in ((318,-1,(2,6,1)), (410,1,(-1,1,0)), (303,1,(2,-2,1))):
        d = DATA/f"hopf-{seed}"
        structures = mol_at(TYPES/"hopf-min-32.sdf",d/"geom.xyz")
        coords, cycles, bridge = molecular_polygons(structures)
        diagram = exact_diagram(coords,cycles,view,bridge)
        assert canonical(diagram) == canonical(closed_braid(2,(1,1)))
        for case in (d,DATA/f"hopf-{seed}-center",DATA/f"hopf-{seed}-mirror"):
            first = read_spectrum(case/"tda.dat")[0]
            target = -sign if case.name.endswith("-mirror") else sign
            assert first.f_length > .10
            assert min(target*first.r_length,target*first.r_velocity_corrected)>4.
    frequency = {k: harmonic(DATA/f"hopf-{k}") for k in HESS}
    assert frequency == {301:-2.94,303:7.45,312:4.11,318:9.52,323:2.83,409:6.43,410:9.22,411:4.43}
    assert 10.07 < (energy(log(DATA/"hopf-410","opt"))-energy(log(DATA/"hopf-318","opt")))*627.5095 <10.10
    assert len(cases) == 85
    print("Lowest internal frequencies (cm^-1):", frequency)
    positive = [n for n in SEEDS if first_bright(read_spectrum(DATA/f"hopf-{n}/tda.dat")).r_velocity_corrected>0]
    assert positive == [303,309,312,403,407,409,410,411]
    print(f"{len(cases)} separately calculated spectra; {len(positive)}/{len(SEEDS)} sampled C64 "
          "geometries have a positive corrected velocity strength at the first bright transition.")
    print("C48 optical interval and continuous carbon paths verified.")


if __name__ == "__main__":
    main()
