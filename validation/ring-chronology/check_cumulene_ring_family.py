"""Check planar and axial shared-donor ring baselines with Centres 1.0."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import rdkit
from rdkit import Chem

from check_cumulene_interior import HERE, cross, difference, dot, pinned


def hand(points, reflected):
    if reflected:
        points = [(-x, y, z) for x, y, z in points]
    u, v, w = [difference(p, points[3]) for p in points[:3]]
    volume = dot(u, cross(v, w))
    if volume == 0:
        raise ValueError("degenerate geometry")
    return 2 if volume < 0 else 1


def graph(order, reflected):
    """Write the relative donor and terminal configurations in SMILES atom order."""
    size = order + 3
    stem = "C" * size
    pendant = stem + "[C+](" + stem + ")" + "[C]" * order + "CC"
    smiles = "CC" + "=C" * (order + 2) + "1" + stem + "C(" + pendant + ")" + stem + "1"
    mol = Chem.AddHs(Chem.MolFromSmiles(smiles))
    if mol.GetNumAtoms() != 14 * order + 55:
        raise ValueError(f"unexpected explicit atom count at order {order}")

    ring_end = order + 3
    donor = ring_end + size + 1
    left, tether = donor - 1, donor + 1
    neighbours = mol.GetAtomWithIdx(donor).GetNeighbors()
    right, = [a.GetIdx() for a in neighbours if a.GetAtomicNum() == 6 and a.GetIdx() not in (left, tether)]
    hydrogen, = [a.GetIdx() for a in neighbours if a.GetAtomicNum() == 1]
    points = [(4, 0, -14), (-4, 0, -14), (0, 4, -22), (0, -4, -22)]
    donor_hand = hand(points, reflected)

    middle = 1 + (order + 2) // 2
    lines = [f"A {a.GetAtomicNum()} {a.GetFormalCharge()}" for a in mol.GetAtoms()]
    for bond in mol.GetBonds():
        lines.append(f"B {bond.GetBeginAtomIdx()} {bond.GetEndAtomIdx()} {int(bond.GetBondTypeAsDouble())}")
    lines.append(f"T {donor} {left} {right} {tether} {hydrogen} {donor_hand}")
    if order % 2:
        # The left ring neighbour and far methyl lie on the same side in both geometries.
        carrier = mol.GetBondBetweenAtoms(middle, middle + 1).GetIdx()
        lines.append(f"X {ring_end} 1 {ring_end + 1} 0 {carrier} 2")
    else:
        ring_neighbours = mol.GetAtomWithIdx(ring_end).GetNeighbors()
        second, = [a.GetIdx() for a in ring_neighbours if a.GetIdx() not in (ring_end - 1, ring_end + 1)]
        far_h, = [a.GetIdx() for a in mol.GetAtomWithIdx(1).GetNeighbors() if a.GetAtomicNum() == 1]
        axial_hand = hand([(4, 0, -2), (-4, 0, -2), (0, 4, 14), (0, -4, 14)], reflected)
        lines.append(f"Y {middle} {ring_end} 1 {ring_end + 1} {second} 0 {far_h} {axial_hand}")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("centres_jar", type=Path)
    args = parser.parse_args()
    if rdkit.__version__ != "2025.09.6":
        raise ValueError("RDKit 2025.09.6 required")
    jar = pinned(args.centres_jar.resolve(), "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd")
    for orders in ((1, 9, 15), (2, 8, 12)):
        check_orders(jar, orders)


def check_orders(jar, orders):
    planar = bool(orders[0] % 2)
    with TemporaryDirectory() as directory:
        inputs = []
        expected = []
        for order in orders:
            for reflected in (False, True):
                name = f"order-{order}-mirror-{int(reflected)}.graph"
                (Path(directory) / name).write_text(graph(order, reflected))
                inputs.append(name)
                label = ("seqCis" if reflected else "seqTrans") if planar else "m"
                expected.extend(f"{name} {direction} {label}" for direction in (0, 1))
        # The adapter uses boxed Integer atom and bond identities. Cover every ID.
        max_id = 14 * max(orders) + 55
        result = subprocess.run(
            ["java", "-Xmx256m", "-XX:-UsePerfData", f"-XX:AutoBoxCacheMax={max_id}", "-cp", str(jar),
             str(HERE / "CumuleneInteriorCentres.java"), *inputs],
            cwd=directory, capture_output=True, text=True, check=True, timeout=150,
        )
        # The pinned extended-tetrahedral auxiliary calculation visits the two
        # immediate neighbours of the midpoint instead of the distant termini.
        # The primary axis calculation traces the full chain. Record both outcomes.
        diagnostics = [] if planar else ["Stereo Focus mismatch!"] * (2 * len(expected))
        if result.stdout.splitlines() != expected or result.stderr.splitlines() != diagnostics:
            raise ValueError(f"Centres output mismatch:\n{result.stdout}{result.stderr}")
        print(f"{len(expected)} primary Centres readings agree at orders {orders}, "
              f"{len(diagnostics)} auxiliary focus diagnostics")


if __name__ == "__main__":
    main()
