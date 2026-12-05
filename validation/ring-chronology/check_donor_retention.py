"""Separate perception, tetrahedral geometry, and CIP comparison on the directional ring replay."""
import argparse
import csv
from collections import Counter
from pathlib import Path

from rdkit import Chem, __version__

from check_alkene_auxiliaries import pairing
from check_bond_orientation import neighbors, prepared, read, samples, symmetric_labels
from check_donor_geometry import CCW, CW, volume, xyz


MODES = ("legacy", "modern", "four_ligand")
FIELDS = ("forward", "reverse", "forward_seniors", "reverse_seniors", "fresh", "entered")
ANTIPODES = {"shared": (4, 9), "bluebook": (4, 9), "mixed": (9,)}
NO_TAG = Chem.ChiralType.CHI_UNSPECIFIED


def candidate(case, i, rays):
    # The frozen set contains only C/H, with hydrogen isotopes absent.
    return case["atoms"][i] == "C" and len(rays) == 4 and sum(case["atoms"][n] == "H" for n in rays) < 2


def fixed_face(mol, axis, cis):
    p, q, a, _, x, _ = axis
    bond = mol.GetBondBetweenAtoms(p, q)
    bond.SetStereoAtoms(*((a, x) if bond.GetBeginAtomIdx() == p else (x, a)))
    bond.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    mol.RemoveAllConformers()


def ablate(mol, sites, axis, cis):
    """Keep legacy tags elsewhere. Restore only the indicated antipodal tags."""
    raw = Chem.Mol(mol)
    Chem.AssignAtomChiralTagsFromStructure(raw)
    tags = [raw.GetAtomWithIdx(i).GetChiralTag() for i in sites]
    if any(t not in (CW, CCW) for t in tags) or any(mol.GetAtomWithIdx(i).GetChiralTag() != NO_TAG for i in sites):
        raise ValueError("unexpected antipodal tag retention")
    result = []
    for mask in range(1 << len(sites)):
        variant = Chem.Mol(mol)
        for bit, (i, tag) in enumerate(zip(sites, tags, strict=True)):
            if mask & (1 << bit):
                variant.GetAtomWithIdx(i).SetChiralTag(tag)
        fixed_face(variant, axis, cis)
        result.append(read(variant, *axis[:2])[0])
    return result


def inspect(case, mol, axis, reflected, mode, sites):
    points = xyz(case["points"], reflected)
    cis = pairing(points, *axis)
    Chem.AssignStereochemistryFrom3D(mol)
    native = read(Chem.Mol(mol), *axis[:2])[0]
    variants = ablate(mol, sites, axis, cis) if sites and mode == "legacy" else []
    if mode == "four_ligand":
        for i, rays in enumerate(neighbors(mol)):
            if candidate(case, i, rays):
                det = volume(points, rays)
                mol.GetAtomWithIdx(i).SetChiralTag(CCW if det > 0 else CW if det < 0 else NO_TAG)
    fixed_face(mol, axis, cis)
    label, seniors = read(mol, *axis[:2])
    atom_labels = ",".join(mol.GetAtomWithIdx(i).GetProp("_CIPCode") if mol.GetAtomWithIdx(i).HasProp("_CIPCode")
                           else "-" for i in sites)
    return (label, seniors, native), variants, atom_labels


def compare(case, fam, mode):
    (p, q, _), = [b for b in case["bonds"] if b[2] == 2]
    Chem.SetUseLegacyStereoPerception(mode == "legacy")
    dirs, masks, centers = [], [], []
    for mirror in (False, True):
        sides, interventions = [], []
        for reverse in (False, True):
            alt = dict(case, bonds=[(j, i, k) if reverse and k == 2 else (i, j, k) for i, j, k in case["bonds"]])
            mol = prepared(alt, mirror)
            ns = neighbors(mol)
            axis = (p, q, *(n for n in ns[p] if n != q), *(n for n in ns[q] if n != p))
            row, variants, atoms = inspect(case, mol, axis, mirror, mode, ANTIPODES.get(fam, ()))
            sides.append(row)
            interventions.append(variants)
            if reverse and atoms != centers[-1]:
                raise ValueError("antipodal descriptors changed on orientation reversal")
            if not reverse:
                centers.append(atoms)
        dirs.append(sides)
        masks.append(interventions)
    fresh, entered = [symmetric_labels(case, axis, dirs, fresh) for fresh in (True, False)]
    for i, ((f, fs, fn), (r, rs, rn)) in enumerate(dirs):
        yield (f, r, fs, rs, fresh[i], entered[i]), (fn, rn), masks[i], centers[i]


def replay(ref_file, output):
    with ref_file.open() as stream:
        refs = {(r["family"], int(r["seed"]), int(r["mirror"])): tuple(r[k] for k in FIELDS)
                for r in csv.DictReader(stream, delimiter="\t")}
    if len(refs) != 342:
        raise ValueError("expected 342 frozen Lean rows")
    stats = Counter()
    seen = set()
    restored = Counter()
    with output.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["family", "seed", "mirror", "mode", *FIELDS, "native_forward", "native_reverse",
                         "restored_forward_by_mask", "restored_reverse_by_mask", "antipodal_atom_labels"])
        for fam, seed, case in samples():
            for mode in MODES:
                for mirror, (row, native, masks, centers) in enumerate(compare(case, fam, mode)):
                    key = fam, seed, mirror, mode
                    if key in seen:
                        raise ValueError(f"repeated replay row {key}")
                    seen.add(key)
                    ref = refs[fam, seed, mirror]
                    if mode == "modern" and (row[:2] != native or (row != ref and fam != "dependent")):
                        raise ValueError(f"unexpected newer-mode discrepancy at {key}")
                    stats[mode] += row == ref
                    if mode == "four_ligand" and row != ref:
                        raise ValueError(f"matched inputs disagree for {fam} {seed} {mirror}")
                    if fam in ANTIPODES and mode == "legacy":
                        for labels, want in zip(masks, ref[:2], strict=True):
                            if labels[-1] != want or any(x != "-" for x in labels[:-1]):
                                raise ValueError(f"antipodal-tag restoration failed for {fam} {seed} {mirror}")
                        restored[fam] += ref[0] != "-"
                    if fam == "bluebook" and seed == 76192 and mode != "legacy":
                        if row[0] != "E" or centers != "s,s":
                            raise ValueError("published three-site configuration mismatch")
                    writer.writerow([fam, seed, mirror, mode, *row, *native, *[",".join(v) for v in masks], centers])
    if len(seen) != len(refs)*len(MODES):
        raise ValueError("incomplete directional replay")
    if stats != {"legacy": 258, "modern": 322, "four_ligand": 342} or restored != {"shared": 8, "bluebook": 8, "mixed": 48}:
        raise ValueError(f"unexpected totals: {stats}, {restored}")
    print("Exact matches on six directional comparison fields out of 342:", dict(stats))
    print("Recovered assignments after targeted antipodal tag restoration:", dict(restored))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if __version__ != "2025.09.6":
        raise ValueError("requires RDKit 2025.09.6")
    previous = Chem.GetUseLegacyStereoPerception()
    try:
        replay(args.lean, args.output)
    finally:
        Chem.SetUseLegacyStereoPerception(previous)
