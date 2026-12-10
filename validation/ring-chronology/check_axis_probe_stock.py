"""Read a fixed alkene frame after marking each heavy atom outside the C=C.

Every graph keeps carbon-13 on hub X. The additional probe is carbon-13 on
carbon or oxygen-18 on oxygen. Centres receives explicit carrier orders; Jmol
receives Cartesian coordinates and no stereo fields. Atom indices are zero-based.
"""

import argparse
import csv
from collections import Counter
from io import StringIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from rdkit import Chem, rdBase
from rdkit.Chem import AllChem

from check_alkene_auxiliaries import pairing
from check_alkene_axis_actions import CCW, CW, coordinate_block, family, framed
from check_branched_reference_geometry import BINARY, LAUNCHER, SOURCES
from check_cage_tree_rankings import CENTRES_SHA256
from check_figure14_regeneration import pinned
from check_two_ring_alkene_hands import observed, stock_row


def poses(ring, seed):
    """Generate one scaffold and rotate its coordinates to obtain the other pairing."""
    base = Chem.AddHs(ring.mol)
    settings = AllChem.ETKDGv3()
    settings.randomSeed = seed
    settings.useRandomCoords = True
    settings.numThreads = 1
    settings.maxIterations = 6
    assert AllChem.EmbedMolecule(base, settings) == 0
    parent = Chem.Mol(ring.mol)
    parent.GetAtomWithIdx(ring.axis[0]).SetIsotope(0)
    quarter, = (p for p in parent.GetSubstructMatches(parent, uniquify=False, useChirality=True)
                if p[ring.ports[0]] == ring.ports[1])
    mapping = dict(enumerate(quarter))
    def hydrogens(atom):
        return [v.GetIdx() for v in base.GetAtomWithIdx(atom).GetNeighbors() if v.GetAtomicNum() == 1]

    for i, j in enumerate(quarter):
        mapping.update(zip(hydrogens(i), hydrogens(j), strict=True))
    assert sorted(mapping.values()) == list(range(base.GetNumAtoms()))
    shifted = Chem.Mol(base)
    for i, j in mapping.items():
        shifted.GetConformer().SetAtomPosition(j, base.GetConformer().GetAtomPosition(i))
    result = {}
    for pose in (base, shifted):
        # Audit the rounded coordinates actually supplied to Jmol.
        parsed = Chem.MolFromMolBlock(coordinate_block(pose), sanitize=False, removeHs=False)
        points = parsed.GetConformer().GetPositions()
        a, b, c, d = ring.ports
        cis = pairing(points, *ring.axis, a, c, b, d)
        Chem.AssignAtomChiralTagsFromStructure(parsed, replaceExistingTags=True)
        for atom in pose.GetAtoms():
            if atom.GetChiralTag() in (CW, CCW):
                assert parsed.GetAtomWithIdx(atom.GetIdx()).GetChiralTag() == atom.GetChiralTag()
        result[cis] = pose
    assert set(result) == {False, True}
    return result


def expected(ring, site, cis):
    """Observed positional pattern for the four tested scaffolds, in family() order."""
    if site is None:
        return "-"
    if site in ring.ports:
        z_when_cis = ring.ports.index(site) % 2 == 1
    else:
        first_segment = max(ring.ports) + 1
        width, remainder = divmod(ring.mol.GetNumAtoms() - first_segment, len(ring.ports))
        assert remainder == 0
        segment = (site - first_segment) // width
        z_when_cis = segment % 2 == 0
    return "Z" if cis == z_when_cis else "E"


def jmol_read(work, jar, sources, keys):
    with ZipFile(sources) as archive:
        launcher = work / LAUNCHER
        launcher.parent.mkdir(parents=True)
        launcher.write_bytes(archive.read(LAUNCHER))
    script = work / "probe.spt"
    commands = []
    for key in keys:
        commands.extend((f'load "{key}.mol"', "calculate chirality",
                         f'print "FOCUS {key} [" + {{atomno=1}}.chirality + "," + {{atomno=2}}.chirality + "]"'))
    script.write_text("\n".join([*commands, 'print "PROBE_DONE"', ""]))
    proc = subprocess.run(["java", "-Xmx512m", "-Djava.awt.headless=true", "-cp", str(jar),
                           str(launcher), "-nos", str(script)], cwd=work, capture_output=True,
                          text=True, check=True, timeout=240)
    log = (proc.stdout + proc.stderr).splitlines()
    assert log.count("PROBE_DONE") == 1 and not any("script ERROR" in line for line in log)
    result = {}
    for line in log:
        if line.startswith("FOCUS "):
            _, key, pair = line.split()
            left, right = pair[1:-1].split(",")
            assert left == right and key not in result, line
            result[key] = left or "-"
    assert result.keys() == set(keys)
    return result


def run(folder, centres, jmol, sources):
    if rdBase.rdkitVersion != "2025.09.6":
        raise ValueError(f"Expected RDKit 2025.09.6, found {rdBase.rdkitVersion}")
    centres = pinned(centres.resolve(), CENTRES_SHA256)
    jmol = pinned(jmol.resolve(), BINARY)
    sources = pinned(sources.resolve(), SOURCES)
    folder.mkdir(parents=True, exist_ok=True)
    frames = StringIO()
    rows = {}
    with TemporaryDirectory(dir=folder) as temporary:
        work = Path(temporary).resolve()
        for kind in ("ether", "hydrocarbon"):
            for n in (4, 8):
                ring = family(n, kind, label=0)
                geometries = poses(ring, 101 if (kind, n) == ("hydrocarbon", 8) else 1006)
                for site in [None, *(a.GetIdx() for a in ring.mol.GetAtoms() if a.GetIdx() not in ring.axis)]:
                    for cis, pose in geometries.items():
                        drawing = framed(ring, trans=not cis).mol
                        coords = Chem.Mol(pose)
                        mass = 0
                        if site is not None:
                            mass = {6: 13, 8: 18}[drawing.GetAtomWithIdx(site).GetAtomicNum()]
                            drawing.GetAtomWithIdx(site).SetIsotope(mass)
                            coords.GetAtomWithIdx(site).SetIsotope(mass)
                        bond = drawing.GetBondBetweenAtoms(*ring.axis)
                        assert tuple(bond.GetStereoAtoms()) == ring.ports[:2]
                        letter = observed(drawing, bond.GetIdx()) or "-"
                        key = f"{kind}-{n}-{site}-{'cis' if cis else 'trans'}"
                        target = expected(ring, site, cis)
                        assert letter == target, (key, letter, target)
                        stock_row(frames, key, drawing, ring.axis, target)
                        (work / f"{key}.mol").write_text(coordinate_block(coords))
                        rows[key] = (kind, n, site, mass, cis, letter)
        here = Path(__file__).resolve().parent
        subprocess.run(["javac", "-cp", str(centres), "-d", str(work), str(here / "CentresProbe.java"),
                        str(here / "MixedRingOrderOracle.java")], check=True)
        proc = subprocess.run(["java", "-Xmx512m", "-cp", f"{centres}:{work}", "MixedRingOrderOracle"],
                              input=frames.getvalue(), capture_output=True, text=True, timeout=240)
        if proc.returncode:
            raise RuntimeError(proc.stderr or proc.stdout)
        assert proc.stdout.strip() == f"Stock Centres 1.0 matched {len(rows)} supplied focus readings."
        jmol_readings = jmol_read(work, jmol, sources, rows)
    assert len(rows) == 280
    for key, row in rows.items():
        assert jmol_readings[key] == row[-1], (key, jmol_readings[key], row[-1])
    with (folder / "axis-probe-stock.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("family", "n", "probe_atom", "probe_mass", "P0_P1", "RDKit", "Centres", "Jmol"))
        for key, (kind, n, site, mass, cis, letter) in rows.items():
            writer.writerow((kind, n, site if site is not None else "-", mass, "cis" if cis else "trans",
                             letter, letter, jmol_readings[key]))
    for kind in ("ether", "hydrocarbon"):
        for n in (4, 8):
            subset = [key for key, (k, size, site, mass, cis, letter) in rows.items()
                      if (k, size) == (kind, n) and cis and site is not None]
            print(kind, n, "P0/P1 cis (Centres,Jmol)", dict(Counter((rows[k][-1], jmol_readings[k]) for k in subset)))
            assert {rows[k][-1] for k in subset} == {"E", "Z"}
    print(f"Checked {len(rows)} literal bond frames across all three engines.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("folder", "centres", "jmol", "sources"):
        parser.add_argument(name, type=Path)
    run(**vars(parser.parse_args()))
