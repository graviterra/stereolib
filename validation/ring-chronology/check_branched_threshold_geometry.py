"""Coordinate replay of the near-F/fork-I ring-size threshold in pinned Jmol."""

import argparse
import subprocess
from hashlib import sha256
from itertools import product
from pathlib import Path
from zipfile import ZipFile

from check_branched_reference_geometry import BINARY, LAUNCHER, SOURCES, coordinates
from check_donor_geometry import volume
from check_two_ring_alkene_hands import CCW, CW, DOUBLE, SINGLE, ST
from rdkit import Chem, rdBase


def threshold_graph(n, opposite, cis):
    """Enter every tag in a named carrier order, independently for each ring."""
    if n < 3:
        raise ValueError("A carbon ring requires at least three atoms")
    m = Chem.RWMol()
    named = {}
    frames = {}

    def atom(name, z, parent=None, bond=SINGLE):
        idx = m.AddAtom(Chem.Atom(z))
        named[name] = idx
        if parent is not None:
            m.AddBond(named[parent], idx, bond)
        return idx

    def frame(node, carriers, clockwise):
        target = [named[x] for x in carriers]
        center = m.GetAtomWithIdx(named[node])
        order = [target.index(a.GetIdx()) for a in center.GetNeighbors()]
        assert sorted(order) == list(range(len(target)))
        odd = sum(a > b for i, a in enumerate(order) for b in order[i + 1 :]) % 2
        center.SetChiralTag(CW if clockwise ^ bool(odd) else CCW)
        frames[named[node]] = target, clockwise

    atom("outside", 6)
    atom("Cl", 17, "outside")
    atom("F", 9, "outside")
    atom("ring", 6, "outside", DOUBLE)
    # Put the n-3 intervening methylenes between the configured near atoms.
    path = ["L", *(f"m{i}" for i in range(n - 3)), "R"]
    parent = "ring"
    for name in path:
        atom(name, 6, parent)
        parent = name
    m.AddBond(named["R"], named["ring"], SINGLE)
    for side, words, onward in (
        ("L", ((1, 1, 1), (1, 1, 0)), path[1]),
        ("R", ((1, 0, 1), (1, 1, 0)), path[-2]),
    ):
        fork, fnear = side + "fork", side + "F"
        atom(fork, 6, side)
        atom(fnear, 9, side)
        # The original left and right local tags become the same hand in this
        # common [ring, onward, fork, F] carrier order.
        frame(side, ["ring", onward, fork, fnear], True)
        branches = []
        for k, word in enumerate(words):
            junction = side + str(k)
            branches.append(junction)
            atom(junction, 6, fork)
            daughters = []
            for t, pair in enumerate(((9, 17), (35, 53))):
                d = junction + str(t)
                daughters.append(d)
                atom(d, 6, junction)
                atom(d + "a", pair[0], d)
                atom(d + "b", pair[1], d)
                frame(d, [junction, d + "a", d + "b"], bool(word[1 + t]))
            frame(junction, [fork, *daughters], bool(word[0]))
        atom(side + "I", 53, fork)
        frame(fork, [side, *branches, side + "I"], side == "L" or not opposite)
    axis = m.GetBondBetweenAtoms(named["outside"], named["ring"])
    axis.SetStereoAtoms(named["Cl"], named["L"])
    axis.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    Chem.SanitizeMol(m)
    (ring_atoms,) = m.GetRingInfo().AtomRings()
    assert len(frames) == 16 and len(ring_atoms) == n
    return m.GetMol(), (named["outside"], named["ring"]), frames


def bond_table(mol):
    return sorted(
        (
            min(b.GetBeginAtomIdx(), b.GetEndAtomIdx()),
            max(b.GetBeginAtomIdx(), b.GetEndAtomIdx()),
            b.GetBondType(),
        )
        for b in mol.GetBonds()
    )


def check_named_geometry(mol, ends, frames, path, cis):
    restored = Chem.MolFromMolFile(str(path), removeHs=False, sanitize=False)
    written = Chem.AddHs(mol)
    assert [a.GetAtomicNum() for a in written.GetAtoms()] == [
        a.GetAtomicNum() for a in restored.GetAtoms()
    ]
    assert bond_table(written) == bond_table(restored)
    pts = restored.GetConformer().GetPositions()
    determinants = []
    for idx, (ids, cw) in frames.items():
        neighbors = restored.GetAtomWithIdx(idx).GetNeighbors()
        hs = [a.GetIdx() for a in neighbors if a.GetAtomicNum() == 1]
        assert len(ids) + len(hs) == 4
        determinant = volume(pts, ids + hs)
        assert determinant != 0 and (determinant < 0) == cw, (path, idx)
        determinants.append(abs(determinant))
    # Project the exterior Cl,F and the two ring rays into the plane normal
    # to the double bond. Store all four pairwise cosines independently.
    axis = mol.GetBondBetweenAtoms(*ends)
    marked = list(axis.GetStereoAtoms())
    direction = pts[ends[1]] - pts[ends[0]]
    direction /= (direction @ direction) ** 0.5
    vectors = []
    for i, end in enumerate(ends):
        others = [
            a.GetIdx()
            for a in mol.GetAtomWithIdx(end).GetNeighbors()
            if a.GetIdx() not in (ends[1 - i], marked[i])
        ]
        (other,) = others
        rays = []
        for carrier in (marked[i], other):
            vector = pts[carrier] - pts[end]
            planar = vector - direction * (vector @ direction)
            rays.append(planar / (planar @ planar) ** 0.5)
        vectors.append(rays)
    cosines = [a @ b for a in vectors[0] for b in vectors[1]]
    signs = (cis, not cis, not cis, cis)
    assert all(
        v != 0 and (v > 0) == sign for v, sign in zip(cosines, signs, strict=True)
    )
    return min(determinants), *cosines


def run(folder, jar, sources, java):
    for path, expected in ((jar, BINARY), (sources, SOURCES)):
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"Unexpected Jmol release file {path}")
    folder.mkdir(parents=True, exist_ok=True)
    launcher = folder / LAUNCHER
    launcher.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(sources) as archive:
        launcher.write_bytes(archive.read(LAUNCHER))
    commands = []
    rows = {}
    geometry = ["case\tmin-abs-tetra-volume-A3\tCl-L\tCl-R\tF-L\tF-R"]
    for n, opposite, cis in product((3, 4, 5, 6, 10), (False, True), (True, False)):
        key = f"ring{n}-opp{int(opposite)}-cis{int(cis)}"
        m, ends, frames = threshold_graph(n, opposite, cis)
        path = folder / (key + ".mol")
        coordinates(m, ends, cis, path)
        measurements = check_named_geometry(m, ends, frames, path, cis)
        geometry.append("\t".join([key, *(f"{x:.8f}" for x in measurements)]))
        Chem.SetDoubleBondNeighborDirections(m)
        expected = "E" if ((n == 3) ^ opposite) == cis else "Z"
        rows[key] = n, int(opposite), int(cis), expected, Chem.MolToSmiles(m)
        commands.extend(
            (
                f'load "{path.name}"',
                "calculate chirality",
                (
                    f'print "FOCUS {key} " + {{atomno=1}}.chirality + " " + '
                    '{atomno=4}.chirality + " " + {atomno=4}.cipRule'
                ),
            )
        )
    (folder / "geometry.tsv").write_text("\n".join(geometry) + "\n")
    script = folder / "measure.spt"
    script.write_text("\n".join(commands) + "\n")
    result = subprocess.run(
        [
            java,
            "-Xmx256m",
            "-Djava.awt.headless=true",
            "-cp",
            str(jar.resolve()),
            str(launcher.resolve()),
            "-nos",
            str(script.resolve()),
        ],
        cwd=folder,
        text=True,
        capture_output=True,
        check=True,
        timeout=180,
    )
    (folder / "jmol.log").write_text(result.stdout)
    observed = [
        line.split()[1:]
        for line in result.stdout.splitlines()
        if line.startswith("FOCUS ")
    ]
    assert len(observed) == len(rows) and set(rows) == {r[0] for r in observed}
    with (folder / "results.tsv").open("w") as out:
        print(
            "ring\topposite\tcis\tprediction\tJmol-exterior\tJmol-ring\tJmol-ring-rule\tSMILES",
            file=out,
        )
        for key, exterior, ring, rule in observed:
            n, opposite, cis, expected, smiles = rows[key]
            print(
                n,
                opposite,
                cis,
                expected,
                exterior,
                ring,
                rule,
                smiles,
                sep="\t",
                file=out,
            )
    assert all(e == r == rows[k][3] and rule == "4b" for k, e, r, rule in observed), (
        observed
    )
    print(f"RDKit {rdBase.rdkitVersion}: 20 geometries, 320 named tetrahedral frames")
    print(
        f"Jmol 14.29.17: {sum(e == r == rows[k][3] for k, e, r, _ in observed)}/20 predictions"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("output", "jar", "sources"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--java", default="java")
    args = parser.parse_args()
    run(args.output.resolve(), args.jar, args.sources, args.java)
