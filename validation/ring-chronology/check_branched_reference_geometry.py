"""Measure the branched Rule 4b control in a ring and its open-chain congeners."""

import argparse
import subprocess
from hashlib import sha256
from itertools import product
from pathlib import Path
from zipfile import ZipFile

from check_alkene_auxiliaries import pairing
from check_branched_twin_forks import molecule
from check_donor_geometry import volume
from check_two_ring_alkene_hands import CCW, CW, observed, read, stock_row
from rdkit import Chem, rdBase
from rdkit.Chem import AllChem

BINARY = "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07"
SOURCES = "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9"
LAUNCHER = "org/openscience/jmol/app/JmolData.java"


def structure(tail, fluorinated, opposite, cis):
    mol, ends, forks = molecule(
        ((1, 1, 1), (1, 1, 0)), ((1, 0, 1), (1, 1, 0)), opposite, (), cis
    )
    mol = Chem.RWMol(mol)
    if fluorinated:
        for atom in forks:
            # The new bond occupies the final (formerly implicit-H) slot.
            mol.AddBond(atom, mol.AddAtom(Chem.Atom(9)), Chem.BondType.SINGLE)
    if tail:
        # Leave equally long alkyl groups on atoms 4 and 12. Delete
        # in descending order to preserve the remaining local frames.
        for atom in reversed(range(5 + tail, 12 - tail)):
            mol.RemoveAtom(atom)
    Chem.SanitizeMol(mol)
    return mol.GetMol(), ends


def coordinates(mol, ends, cis, path):
    graph = Chem.AddHs(mol)
    settings = AllChem.ETKDGv3()
    settings.randomSeed = 321
    settings.useRandomCoords = True
    settings.numThreads = 1
    if AllChem.EmbedMolecule(graph, settings) != 0:
        raise ValueError(f"Embedding failed for {path.stem}")
    Chem.MolToMolFile(graph, str(path), includeStereo=False)
    # Audit the rounded coordinates that the external reader actually sees.
    written = Chem.MolFromMolFile(str(path), removeHs=False, sanitize=False)
    pts = written.GetConformer().GetPositions()
    for atom in graph.GetAtoms():
        tag = atom.GetChiralTag()
        if tag in (CW, CCW):
            neighbors = [a.GetIdx() for a in atom.GetNeighbors()]
            sign = volume(pts, neighbors)
            assert sign and (sign < 0) == (tag == CW)
    axis = graph.GetBondBetweenAtoms(*ends)
    x, y = axis.GetStereoAtoms()
    other = [
        next(
            a.GetIdx()
            for a in graph.GetAtomWithIdx(v).GetNeighbors()
            if a.GetIdx() not in (w, marked)
        )
        for v, w, marked in ((*ends, x), (*reversed(ends), y))
    ]
    assert pairing(pts, *ends, x, other[0], y, other[1]) == cis


def run(folder, java, jar, sources):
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
    with (folder / "frames.tsv").open("w") as stream:
        for tail, fluorinated, opposite, cis in product(
            range(4), (False, True), (False, True), (False, True)
        ):
            key = f"{tail}-{int(fluorinated)}-{int(opposite)}-{int(cis)}"
            mol, ends = structure(tail, fluorinated, opposite, cis)
            # With an R reference, the changed terminal favours the right.
            # At opposite fork parity the H and F scaffolds differ at the fork.
            right_wins = fluorinated or not opposite
            expected = "E" if right_wins == cis else "Z"
            axis = mol.GetBondBetweenAtoms(*ends)
            rdkit = observed(mol, axis.GetIdx())
            if tail == 0:
                result = read(mol, bond_index=axis.GetIdx())
                endpoint = next(e for e in result.ends if e.atom == ends[1])
                check = (
                    (expected, "4b", 2 if opposite else 4)
                    if fluorinated
                    else (None, None, None)
                )
                assert (result.descriptor, endpoint.rule, endpoint.sphere) == check
            stock_row(stream, key, mol, ends, expected)
            path = folder / f"{key}.mol"
            coordinates(mol, ends, cis, path)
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
            rows[key] = (rdkit, expected)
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
        timeout=120,
        check=True,
    )
    (folder / "jmol.log").write_text(result.stdout)
    measured = [
        line.split()[1:]
        for line in result.stdout.splitlines()
        if line.startswith("FOCUS ")
    ]
    assert len(measured) == len(rows) and {m[0] for m in measured} == rows.keys()
    with (folder / "results.tsv").open("w") as stream:
        print(
            "tail-F-opposite-cis\tRDKit\tJmol\tJmol-rule\tcanonical-SMILES", file=stream
        )
        for key, left, right, rule in measured:
            rdkit, expected = rows[key]
            assert left == right == expected and rule == "4b", (key, left, right, rule)
            tail, fluorinated, opposite, cis = map(int, key.split("-"))
            mol, _ = structure(tail, fluorinated, opposite, cis)
            Chem.SetDoubleBondNeighborDirections(mol)
            print(key, rdkit, left, rule, Chem.MolToSmiles(mol), sep="\t", file=stream)
    print(
        f"{len(measured)} coordinate-verified structures. Jmol 14.29.17 matched all "
        f"predictions under the R reference. RDKit {rdBase.rdkitVersion} differed on "
        f"{sum(a != b for a, b in rows.values())} entered frames."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("output", "jar", "sources"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--java", default="java")
    args = parser.parse_args()
    run(args.output.resolve(), args.java, args.jar, args.sources)
