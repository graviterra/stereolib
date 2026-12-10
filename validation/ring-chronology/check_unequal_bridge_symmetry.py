"""Compare stock E/Z assignments for two unequal bridges spanning one C=C.

The end-exchanging map reverses each bridge without exchanging the bridges.
Both endpoints therefore prefer corresponding attachments: each bridge is cis
in Z and trans in E. The isotope control labels the midpoint of the odd bridge.
Only the natural molecule is used for [10.8.0], in which both lengths are even.
The geometry of a short ring's formal trans frame is not modeled.

Run with RDKit 2025.09.6, a JDK, and the pinned Centres and Jmol jars.
Input and output atom indices start at zero. All exported 3D files place the
two hubs first. The mol_to_input column maps their heavy atoms to the original
SMILES indices used in the other columns.
"""

import argparse
import csv
from io import StringIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase
from rdkit.Chem import AllChem, rdMolTransforms

from check_alkene_auxiliaries import pairing
from check_alkene_axis_actions import coordinate_block
from check_axis_probe_stock import jmol_read
from check_branched_reference_geometry import BINARY, SOURCES
from check_cage_tree_rankings import CENTRES_SHA256
from check_figure14_regeneration import pinned
from check_two_ring_alkene_hands import observed, stock_row
from polycyclic_alkene_priority import read

LENGTHS = ((2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (6, 7), (8, 7), (8, 9),
           (9, 10), (10, 9), (10, 8), (10, 11), (12, 11), (12, 13))


def scaffold(a, b):
    smiles = 'C1' + 'C' * (a - 1) + 'C2=C1' + 'C' * (b - 1) + 'C2'
    mol = Chem.MolFromSmiles(smiles)
    x, y = a, a + 1
    # In the SMILES, the first bridge is traversed BEFORE reaching X. Its
    # attachments at X,Y are p,q. The second bridge is traversed from Y to X.
    p, q, u, v = a - 1, 0, a + b + 1, a + 2
    exchange = (*reversed(range(a)), y, x, *reversed(range(y + 1, mol.GetNumAtoms())))
    assert exchange in mol.GetSubstructMatches(mol, uniquify=False)
    assert tuple(exchange[i] for i in (x, y, p, q, u, v)) == (y, x, q, p, v, u)
    midpoint = next((i for i, image in enumerate(exchange) if i == image), None)
    return smiles, mol, (x, y), (p, q, u, v), exchange, midpoint


def model(drawing, axis, ports, cis):
    """Require an MMFF-converged pose and verify all four rounded carrier projections."""
    x, y = axis
    p, q, u, v = ports
    for seed in range(1, 31):
        geo = Chem.AddHs(drawing)
        settings = AllChem.ETKDGv3()
        settings.randomSeed = seed
        settings.maxIterations = 6
        settings.useRandomCoords = True
        settings.numThreads = 1
        if AllChem.EmbedMolecule(geo, settings) != 0:
            continue
        if AllChem.MMFFOptimizeMolecule(geo, maxIters=1000) != 0:
            continue
        rounded = Chem.MolFromMolBlock(coordinate_block(geo), removeHs=False, sanitize=False)
        conf = rounded.GetConformer()
        try:
            same = pairing(conf.GetPositions(), x, y, p, u, q, v)
        except ValueError:
            continue
        if same == cis:
            angles = [rdMolTransforms.GetDihedralDeg(conf, i, x, y, j)
                      for i, j in ((p, q), (p, v), (u, q), (u, v))]
            return geo, seed, rdMolTransforms.GetBondLength(conf, x, y), angles
    raise ValueError(f"No verified geometry obtained for {axis} {ports} cis={cis}")


def run(folder, centres, jmol, sources):
    if rdBase.rdkitVersion != "2025.09.6":
        raise ValueError(f"Expected RDKit 2025.09.6, found {rdBase.rdkitVersion}")
    centres = pinned(centres.resolve(), CENTRES_SHA256)
    jmol = pinned(jmol.resolve(), BINARY)
    sources = pinned(sources.resolve(), SOURCES)
    folder = folder.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    rows = {}
    coords = {}
    frames = StringIO()
    for a, b in LENGTHS:
        smiles, mol, axis, ports, exchange, midpoint = scaffold(a, b)
        for cis in (True, False):
            geometry = "cis" if cis else "trans"
            target = "Z" if cis else "E"
            opposite = "E" if cis else "Z"
            drawn = Chem.Mol(mol)
            bond = drawn.GetBondBetweenAtoms(*axis)
            bond.SetStereoAtoms(*ports[:2])
            bond.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
            pose = model(drawn, axis, ports, cis) if cis or min(a, b) >= 6 else None
            for mark in ((None, midpoint) if midpoint is not None else (None,)):
                name = f"b{a}-{b}-{geometry}-" + ("natural" if mark is None else "13C")
                sample = Chem.Mol(drawn)
                if mark is not None:
                    sample.GetAtomWithIdx(mark).SetIsotope(13)
                assert exchange in sample.GetSubstructMatches(sample, uniquify=False)
                axis_index = sample.GetBondBetweenAtoms(*axis).GetIdx()
                public = read(sample, bond_index=axis_index).descriptor
                literal = observed(sample, axis_index)
                assert (public, literal) == (target, opposite), (name, public, literal)
                stock_row(frames, name, sample, axis, opposite)
                row = dict(case=name, bridge_a=a, bridge_b=b, smiles=smiles, axis=axis,
                           bridge_a_refs=ports[:2], bridge_b_refs=ports[2:], isotope=mark,
                           end_exchange=exchange, bridge_relation=geometry, symmetry=target,
                           public=public, RDKit_literal=literal, Centres=opposite, RDKit_3D=None,
                           Jmol=None, mol_to_input=None, seed=None, length_A=None, dihedrals_deg=None,
                           directional_smiles=None, RDKit_SMILES=None)
                if pose is not None:
                    geo, seed, length, angles = pose
                    geo = Chem.Mol(geo)
                    if mark is not None:
                        geo.GetAtomWithIdx(mark).SetIsotope(13)
                    order = [*axis, *(i for i in range(geo.GetNumAtoms()) if i not in axis)]
                    block = coordinate_block(Chem.RenumberAtoms(geo, order))
                    parsed = Chem.MolFromMolBlock(block, removeHs=False)
                    # This asks the normal RDKit coordinate reader to perceive the
                    # frame, then invokes the modern CIP labeler on that input.
                    focus = parsed.GetBondBetweenAtoms(0, 1)
                    reading = observed(parsed, focus.GetIdx()) or "-"
                    directional = Chem.MolToSmiles(Chem.RemoveHs(parsed))
                    from_smiles = Chem.MolFromSmiles(directional)
                    alkene, = (b for b in from_smiles.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
                    smiles_reading = observed(from_smiles, alkene.GetIdx()) or "-"
                    if min(a, b) >= 6:
                        assert (reading, smiles_reading) == (opposite, opposite), name
                    path = folder / f"{name}.mol"
                    path.write_text(block)
                    coords[name] = path
                    row.update(RDKit_3D=reading, seed=seed, length_A=round(length, 4),
                               dihedrals_deg=[round(t, 2) for t in angles],
                               mol_to_input=order[:mol.GetNumAtoms()],
                               directional_smiles=directional, RDKit_SMILES=smiles_reading)
                rows[name] = row
    here = Path(__file__).resolve().parent
    with TemporaryDirectory(dir=folder) as scratch:
        work = Path(scratch)
        subprocess.run(["javac", "-cp", str(centres), "-d", str(work), str(here / "CentresProbe.java"),
                        str(here / "MixedRingOrderOracle.java")], check=True)
        result = subprocess.run(["java", "-Xmx512m", "-cp", f"{centres}:{work}", "MixedRingOrderOracle"],
                                input=frames.getvalue(), capture_output=True, text=True, check=True, timeout=120)
        assert result.stdout.strip() == f"Stock Centres 1.0 matched {len(rows)} supplied focus readings."
        for name, path in coords.items():
            (work / path.name).symlink_to(path)
        readings = jmol_read(work, jmol, sources, coords)
        for name, value in readings.items():
            row = rows[name]
            target = row["symmetry"] if min(row["bridge_a"], row["bridge_b"]) >= 6 else "-"
            assert value == target, (name, value, target)
            row["Jmol"] = value
    (folder / "stock-input.tsv").write_text(frames.getvalue())
    with (folder / "unequal-bridges.tsv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=next(iter(rows.values())), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows.values())
    print(f"Checked {len(rows)} explicit carrier frames and {len(coords)} coordinate records.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("folder", "centres", "jmol", "sources"):
        parser.add_argument(arg, type=Path)
    run(**vars(parser.parse_args()))
