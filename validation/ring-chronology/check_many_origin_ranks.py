"""Realize many distinct return origins at one sphere of a hydrocarbon alkene.

Each side is a binary tree of methines ending in cage or matched pendant modules.
Within each terminal pair, a branched inlet gives the first slot constitutional
priority over the second. The binary branching depth and source sphere agree at
every module. Reports use the original atom numbers; reporter SMILES are acyclic.
"""
import argparse
import csv
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_rule1a_reporter import _hand, _origin_probe, _probe, compare
from polycyclic_alkene_priority import read


def hydrocarbon(ks, crossed):
    if len(ks) < 2 or len(ks) & (len(ks) - 1):
        raise ValueError("Expected a power-of-two number of modules")
    rw = Chem.RWMol()

    def carbon(parent=None):
        idx = rw.AddAtom(Chem.Atom(6))
        if parent is not None:
            rw.AddBond(parent, idx, Chem.BondType.SINGLE)
        return idx

    def chain(parent, n):
        for _ in range(n):
            parent = carbon(parent)
        return parent

    focus, other = carbon(), carbon()
    rw.AddBond(focus, other, Chem.BondType.DOUBLE)
    methyl = carbon(other)
    largest = max(ks)

    def modules(parent, lo, hi, left):
        if hi - lo > 1:
            fork = carbon(parent)
            mid = (lo + hi) // 2
            modules(fork, lo, mid, left)
            modules(fork, mid, hi, left)
            return fork
        k = ks[lo]
        inlet = carbon(parent)
        if lo % 2 == 0:
            carbon(inlet)
        junction = carbon(chain(inlet, 2 * (largest - k)))
        cage = left if not crossed or lo == 0 else not left
        if cage:
            opposite = carbon()
            for _ in range(3):
                last = chain(junction, k - 1)
                rw.AddBond(last, opposite, Chem.BondType.SINGLE)
        else:
            for _ in range(3):
                ring = chain(junction, k)
                last = chain(ring, k - 1)
                rw.AddBond(last, ring, Chem.BondType.SINGLE)
        return inlet

    ports = (modules(focus, 0, len(ks), True), modules(focus, 0, len(ks), False))
    m = rw.GetMol()
    Chem.SanitizeMol(m)
    axis = m.GetBondWithIdx(0)
    axis.SetStereoAtoms(ports[0], methyl)
    axis.SetStereo(Chem.BondStereo.STEREOCIS)
    return m, ports


def readback(smiles):
    m = Chem.MolFromSmiles(smiles)
    for a in m.GetAtoms():
        if a.HasProp("_CIPCode"):
            a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    hands = [a.GetProp("_CIPCode") for a in m.GetAtoms() if a.HasProp("_CIPCode")]
    assert len(hands) == 1
    return hands[0]


def main(out):
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(("module_sizes", "crossed", "sphere", "origin_classes", "physical_carbons",
                     "senior", "letter", "full_reporter_CW", "max_span_only_CW", "reporter_SMILES"))
    # Ascending odd k values make their k and 2k spans pairwise distinct.
    for ks, crossed in (((3, 5), False), ((3, 5), True), ((3, 5, 7, 9), False)):
        m, ports = hydrocarbon(ks, crossed)
        h = Chem.AddHs(m)
        copies = {}
        depth = 2 + (len(ks).bit_length() - 1) + 2 * max(ks)
        base, full = _probe(h, 0, ports, depth + 2, 100_000, copies)
        assert full and _hand(base) is None
        assert set(copies.values()) == {(depth, span) for k in ks for span in (k, 2*k)}
        ans = compare(m, 0, 0, origins=True, max_depth=depth + 2)
        earlier = read(m, bond_index=0)
        assert (ans.status, ans.senior, ans.sphere, ans.clockwise) == (
            "strict_centres_1b", ports[0], depth, "R")
        assert (earlier.ends[0].rule, earlier.ends[0].senior, earlier.ends[0].sphere,
                earlier.descriptor) == ("Centres-1b", ports[0], depth, "Z")
        assert readback(ans.reporter_smiles) == ans.clockwise
        # A first descent by the highest threshold alone loses the parent order.
        coarse = {i: (d, int(span == 2*max(ks))) for i, (d, span) in copies.items()}
        shortcut = _hand(_origin_probe(base, coarse, depth, 100_000))
        assert shortcut == ("S" if crossed else "R")
        writer.writerow((",".join(map(str, ks)), crossed, depth, len(set(copies.values())),
                         m.GetNumAtoms(), ans.senior, earlier.descriptor, ans.clockwise,
                         shortcut, ans.reporter_smiles))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", required=True, type=Path)
    args = parser.parse_args()
    with args.export.open("w", newline="") as out:
        main(out)
