"""Open both copies of each ring and cap the two free ends independently."""
import argparse
import csv
import itertools
import json
from collections import Counter
from pathlib import Path

from rdkit import Chem, __version__
from rdkit.Chem import rdCIPLabeler

from check_alkene_auxiliaries import pairing
from check_bond_orientation import prepared


CAPS = ("hydrogen", "methyl", "methylene")
CASES = Path(__file__).parent / "random-rings/endocyclic-closure/cases.jsonl"


def rays(mol, near, far):
    bonds = [b for b in mol.GetAtomWithIdx(near).GetBonds() if b.GetOtherAtomIdx(near) != far]
    ring, = (b.GetOtherAtomIdx(near) for b in bonds if b.IsInRing())
    pendant, = (b.GetOtherAtomIdx(near) for b in bonds if not b.IsInRing())
    return ring, pendant


def opened(case, p, q, left, right, reverse):
    n = len(case["atoms"])
    mol = Chem.RWMol()
    for offset in (0, n):
        for z in case["atoms"]:
            mol.AddAtom(Chem.Atom(z))
        for i, j, order in case["bonds"]:
            if order == 1:
                mol.AddBond(i+offset, j+offset, Chem.BondType.SINGLE)
    a, b = (q+n, p) if reverse else (p, q+n)
    mol.AddBond(a, b, Chem.BondType.DOUBLE)
    for endpoint, cap in ((q, left), (p+n, right)):
        if cap != "hydrogen":
            end = mol.AddAtom(Chem.Atom("C"))
            mol.AddBond(endpoint, end, Chem.BondType.SINGLE if cap == "methyl" else Chem.BondType.DOUBLE)
    Chem.SanitizeMol(mol)
    mol = Chem.AddHs(mol)
    if mol.GetRingInfo().NumRings() or len(Chem.GetMolFrags(mol)) != 1:
        raise ValueError("control must be a connected acyclic molecule")
    if any(a.GetFormalCharge() or a.GetNumRadicalElectrons() or
           a.GetTotalValence() != (1 if a.GetAtomicNum() == 1 else 4) for a in mol.GetAtoms()):
        raise ValueError("cap left an unsatisfied valence")
    return mol


def branch(mol, parent, here):
    """Rooted labelled-tree isomorphism for an acyclic ligand, independent of CIP."""
    return mol.GetAtomWithIdx(here).GetAtomicNum(), tuple(sorted(
        (int(b.GetBondTypeAsDouble()), branch(mol, here, b.GetOtherAtomIdx(here)))
        for b in mol.GetAtomWithIdx(here).GetBonds() if b.GetOtherAtomIdx(here) != parent))


def outcome(mol, axis, ls, rs, cis):
    p, q = axis
    tied = (branch(mol, p, ls[0]) == branch(mol, p, ls[1]),
            branch(mol, q, rs[0]) == branch(mol, q, rs[1]))
    bond = mol.GetBondBetweenAtoms(p, q)
    forward = bond.GetBeginAtomIdx() == p
    refs = (ls[0], rs[0])
    bond.SetStereoAtoms(*(refs if forward else refs[::-1]))
    bond.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    rdCIPLabeler.AssignCIPLabels(mol)
    if any(tied):
        if bond.HasProp("_CIPCode"):
            raise ValueError("assigned a double bond with isomorphic ligands")
        return "-", tied, None
    if not bond.HasProp("_CIPCode"):
        raise ValueError("no assignment despite distinct hydrocarbon branches")
    seniors = json.loads(bond.GetProp("_CIPNeighborOrder"))
    if not forward:
        seniors.reverse()
    if seniors[0] not in ls or seniors[1] not in rs:
        raise ValueError("unexpected senior atom")
    wins = seniors[0] == ls[0], seniors[1] == rs[0]
    label = bond.GetProp("_CIPCode")
    if label != ("Z" if cis == (wins[0] == wins[1]) else "E"):
        raise ValueError("side pairing inconsistent with reported seniors")
    return label, tied, wins


def lean_rows(path):
    result = {}
    for line in path.read_text().splitlines():
        name, left, right, a, b, label = line.split("\t")
        key = (name, left.rsplit(".", 1)[-1], right.rsplit(".", 1)[-1])
        if key in result:
            raise ValueError("duplicate Lean row")
        result[key] = a.rsplit(".", 1)[-1], b.rsplit(".", 1)[-1], label
    if len(result) != 45:
        raise ValueError("expected five Lean molecules with nine controls each")
    return result


def replay(out, lean):
    expected = lean_rows(lean)
    counts = Counter()
    # Prespecified equal-cap controls distinguish the closure and post-closure cases.
    landmarks = {
        "decyl-0": ("E", "-", "Z"),
        "exocyclic-003": ("E", "-", "Z"),
        "exocyclic-040": ("E", "E", "Z"),
        "didecyl-cis": ("Z", "Z", "Z"),
        "didecyl-trans": ("E", "E", "E"),
    }
    with out.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["source", "cap_q0", "cap_p1", "forward", "reverse", "left_tie", "right_tie"])
        for case in map(json.loads, CASES.read_text().splitlines()):
            (p, q, _), = (b for b in case["bonds"] if b[2] == 2)
            mol = prepared(case, False)
            ls, rs = rays(mol, p, q), rays(mol, q, p)
            cis = pairing(case["points"], p, q, *ls, *rs)
            n = len(case["atoms"])
            for left, right in itertools.product(CAPS, repeat=2):
                fwd, rev = [outcome(opened(case, p, q, left, right, rev),
                                    (p, q+n), ls, tuple(n+x for x in rs), cis) for rev in (False, True)]
                if fwd != rev:
                    raise ValueError("orientation dependence in an acyclic control")
                label, tied, wins = fwd
                key = case["name"], left, right
                if left == right and case["name"] in landmarks and label != landmarks[case["name"]][CAPS.index(left)]:
                    raise ValueError(f"changed equal-cap control at {key}")
                if key in expected:
                    a, b, ans = expected.pop(key)
                    if label != ans or tied != (a == "eq", b == "eq") or (wins and wins != (a == "gt", b == "gt")):
                        raise ValueError(f"independent key or geometry mismatch at {key}")
                writer.writerow([*key, label, rev[0], *tied])
                counts[label] += 1
    if expected or sum(counts.values()) != 504:
        raise ValueError("incomplete fixture coverage")
    print("504 capped controls x two axis directions; 45 cross-checked against complete Lean Rule 1a keys")
    print(dict(sorted(counts.items())))


def dialkyl(ring_size, left_length, right_length):
    """Atom 0=1 is the bond of interest. Each end has one straight pendant."""
    bonds = [(i, (i+1) % ring_size, 2 if i == 0 else 1) for i in range(ring_size)]
    n = ring_size
    for parent, length in ((0, left_length), (1, right_length)):
        for _ in range(length):
            bonds.append((parent, n, 1))
            parent, n = n, n+1
    return {"atoms": ["C"]*n, "bonds": bonds}


def cap_rank(ring_size, near, far, cap):
    if cap != "hydrogen":
        return 1
    path_length = ring_size-1+far
    return (path_length > near) - (path_length < near)


def boundary(out):
    readings = 0
    with out.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["ring_size", "left_length", "right_length", "cis_outcomes", "trans_outcomes"])
        for r, short in itertools.product((8, 9, 10), (1, 3, 6)):
            for delta in (r-3, r-2, r-1, r):
                long = short+delta
                for left, right in ((long, short), (short, long)):
                    case = dialkyl(r, left, right)
                    n = len(case["atoms"])
                    states = [set(), set()]
                    for l, h in itertools.product(CAPS, repeat=2):
                        ranks = cap_rank(r, left, right, l), cap_rank(r, right, left, h)
                        for reverse in (False, True):
                            mol = opened(case, 0, 1, l, h, reverse)
                            for i, cis in enumerate((True, False)):
                                ans = "-" if 0 in ranks else ("Z" if cis == (ranks[0] == ranks[1]) else "E")
                                label, tied, wins = outcome(Chem.Mol(mol), (0, n+1), (r-1, r), (n+2, n+r+left), cis)
                                if label != ans or tied != tuple(v == 0 for v in ranks) or (
                                        wins and wins != tuple(v > 0 for v in ranks)):
                                    raise ValueError(f"length law failed at {(r,left,right,l,h,cis)}")
                                states[i].add(label)
                                readings += 1
                    want = [{"Z"}, {"E"}] if delta <= r-2 else (
                        [{"-", "Z"}, {"-", "E"}] if delta == r-1 else [{"E", "Z"}]*2)
                    if states != want:
                        raise ValueError("incorrect set of reachable descriptors")
                    writer.writerow([r, left, right, *[",".join(sorted(x)) for x in states]])
    print(f"{readings} directed boundary readings across 72 dialkyl inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--boundary", type=Path, required=True)
    args = parser.parse_args()
    if __version__ != "2025.09.6":
        raise ValueError("requires RDKit 2025.09.6")
    replay(args.output, args.lean)
    boundary(args.boundary)
