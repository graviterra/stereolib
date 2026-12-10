"""Replay the four-port ring, the hub-isotope switch, and symmetry controls.

In family(n), the rim runs P_i--O--(CH2)_n--P_(i+1), cyclically, n >= 1.
The axis is X=Y with X joined to P0,P2 and Y to P1,P3. Each port has the
same tetrahedral hand in the ordered frame (hub, forward, backward, H).
The hydrocarbon replaces each O by a configured CH(CH3).

Any axis stabilizer permutes the ports. The rim paths between consecutive
ports are intrinsic after deleting X,Y and pendant leaves. They have a unique
orientation, detected by O or the methyl-bearing carbon. Thus only rotations
act on the ports. Every rotation lifts by matching path positions, pendants,
hydrogens and the covariantly chosen frames. This argument holds for every
n >= 1. The four rotations induce four distinct port actions, regardless of
additional permutations of hydrogens. A hub isotope retains precisely the two
even rotations. A single port isotope retains the identity alone.
"""
import argparse
import csv
from dataclasses import dataclass, replace
from pathlib import Path
from random import Random
import sys

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdinchi, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))

SINGLE = Chem.BondType.SINGLE
DOUBLE = Chem.BondType.DOUBLE
CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


@dataclass(frozen=True)
class Ring:
    mol: Chem.Mol
    axis: tuple[int, int]
    ports: tuple[int, ...]


def set_hand(mol, site, frame):
    # RDKit places the implicit H last. Permute the three heavy neighbors.
    order = [frame.index(a.GetIdx()) for a in mol.GetAtomWithIdx(site).GetNeighbors()]
    assert sorted(order) == [0, 1, 2]
    odd = sum(x > y for i, x in enumerate(order) for y in order[i+1:]) % 2
    mol.GetAtomWithIdx(site).SetChiralTag(CCW if odd else CW)


def family(n, kind="ether", label=None):
    if n < 1 or kind not in {"ether", "hydrocarbon", "symmetric"}:
        raise ValueError("require n >= 1 and a recognized rim")
    mol = Chem.RWMol()
    x, y = [mol.AddAtom(Chem.Atom(6)) for _ in range(2)]
    mol.AddBond(x, y, DOUBLE)
    # Trigonal boron in the symmetric control permits reversing the rim without
    # leaving unresolved tetrahedral carbon frames at the four ports.
    ports = tuple(mol.AddAtom(Chem.Atom(5 if kind == "symmetric" else 6)) for _ in range(4))
    paths = []
    for i, port in enumerate(ports):
        mol.AddBond((x, y)[i % 2], port, SINGLE)
        path = [mol.AddAtom(Chem.Atom(8 if kind == "ether" else 6))]
        path.extend(mol.AddAtom(Chem.Atom(6)) for _ in range(n))
        for a, b in zip([port, *path], [*path, ports[(i+1) % 4]], strict=True):
            mol.AddBond(a, b, SINGLE)
        if kind == "hydrocarbon":
            methyl = mol.AddAtom(Chem.Atom(6))
            mol.AddBond(path[0], methyl, SINGLE)
            set_hand(mol, path[0], [port, path[1], methyl])
        paths.append(path)
    if kind != "symmetric":
        for i, port in enumerate(ports):
            set_hand(mol, port, [(x, y)[i % 2], paths[i][0], paths[i-1][-1]])
    if label is not None:
        mol.GetAtomWithIdx(label).SetIsotope(13)
    mol = mol.GetMol()
    Chem.SanitizeMol(mol)
    assert mol.GetBondBetweenAtoms(x, y).IsInRing()
    return Ring(mol, (x, y), ports)


def framed(ring, trans):
    mol = Chem.Mol(ring.mol)
    focus = mol.GetBondBetweenAtoms(*ring.axis)
    focus.SetStereoAtoms(*ring.ports[:2])
    focus.SetStereo(Chem.BondStereo.STEREOTRANS if trans else Chem.BondStereo.STEREOCIS)
    Chem.SetDoubleBondNeighborDirections(mol)
    return Ring(mol, ring.axis, ring.ports)


def permute(ring):
    order = list(range(ring.mol.GetNumAtoms()))
    Random(60281).shuffle(order)
    return Ring(Chem.RenumberAtoms(ring.mol, order), tuple(order.index(v) for v in ring.axis),
                tuple(order.index(v) for v in ring.ports))


def expected_permutations(shifts, reflect=False):
    directions = (1, -1) if reflect else (1,)
    return {tuple((k + d*i) % 4 for i in range(4)) for d in directions for k in shifts}


def check_actions(ring, wanted, n_orbits):
    from alkene_pairing_action import analyze_pairing, verify_action

    index = ring.mol.GetBondBetweenAtoms(*ring.axis).GetIdx()
    match = analyze_pairing(ring.mol, index)
    assert len(match.actions) == 8 and match.orbit_count == n_orbits, match
    found = set()
    for act in match.actions:
        assert act.status in {"witness", "excluded"}
        if act.status == "excluded":
            assert act.image is None
            continue
        assert verify_action(ring.mol, index, act)
        port_map = tuple(ring.ports.index(act.image[v]) for v in ring.ports)
        assert act.swap_ends == (port_map[0] % 2 != 0)
        # Explicitly apply the map to the edges of one across-axis matching.
        pairs = {frozenset((0, 1)), frozenset((2, 3))}
        mapped = {frozenset(port_map[v] for v in pair) for pair in pairs}
        assert act.exchanges_pairings == (mapped != pairs)
        found.add(port_map)
    assert found == wanted, (found, wanted)
    return match


def replay_rotations(ring, match):
    """Build witness permutations directly from corresponding construction sites."""
    from alkene_pairing_action import verify_action

    mol = Chem.AddHs(ring.mol)
    size = ring.mol.GetNumAtoms()
    # family() emits four equal consecutive blocks after the hubs and ports.
    block_size, remainder = divmod(size - 6, 4)
    assert remainder == 0
    index = ring.mol.GetBondBetweenAtoms(*ring.axis).GetIdx()
    for action in match.actions:
        if action.status != "witness":
            continue
        shift = ring.ports.index(action.image[ring.ports[0]])
        image = [None] * mol.GetNumAtoms()
        for i in range(2):
            image[i] = (i + shift) % 2
        for i, port in enumerate(ring.ports):
            dest = (i + shift) % 4
            image[port] = ring.ports[dest]
            for j in range(block_size):
                image[6 + i*block_size + j] = 6 + dest*block_size + j
        for i in range(size):
            src = [a.GetIdx() for a in mol.GetAtomWithIdx(i).GetNeighbors() if a.GetAtomicNum() == 1]
            dst = [a.GetIdx() for a in mol.GetAtomWithIdx(image[i]).GetNeighbors() if a.GetAtomicNum() == 1]
            for h, k in zip(src, dst, strict=True):
                image[h] = k
        assert verify_action(ring.mol, index, replace(action, image=tuple(image)))


def stock_readings(ring):
    rows = []
    for trans in (False, True):
        m = framed(ring, trans).mol
        focus = m.GetBondBetweenAtoms(*ring.axis)
        rdCIPLabeler.AssignCIPLabels(m)
        descriptor = focus.GetProp("_CIPCode") if focus.HasProp("_CIPCode") else None
        text = Chem.MolToSmiles(m)
        reread = Chem.MolFromSmiles(text)
        double, = [b for b in reread.GetBonds() if b.GetBondType() == DOUBLE]
        rows.append((descriptor, text, str(double.GetStereo())))
    return rows


def standard_inchi(mol):
    value, status, warning, _, _ = rdinchi.MolToInchi(mol)
    assert status == 0 and value.startswith("InChI=1S/"), warning
    return value


def save_table(export, name, rows):
    if export is not None:
        with (export / name).open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)


def check_inchi(export):
    """Compare full Standard InChI strings generated from the literal focus frames."""
    rows = []
    for kind, n in (("ether", 4), ("hydrocarbon", 4), ("ether", 8)):
        for label, expected in ((None, 1), (0, 2)):
            ring = family(n, kind, label)
            identifiers = set()
            for trans in (False, True):
                sample = framed(ring, trans)
                value = standard_inchi(sample.mol)
                assert value == standard_inchi(permute(sample).mol)
                identifiers.add(value)
                rows.append(dict(kind=kind, n=n, hub="13C" if label is not None else "C",
                                 P0_P1="trans" if trans else "cis",
                                 formula=rdMolDescriptors.CalcMolFormula(sample.mol, separateIsotopes=True),
                                 standard_inchi=value, inchikey=Chem.InchiToInchiKey(value)))
            assert len(identifiers) == expected
            print("Standard InChI", rdinchi.GetInchiVersion(), kind, "n", n, "hub isotope",
                  label is not None, sorted(Chem.InchiToInchiKey(v) for v in identifiers))
    save_table(export, "literal-frames.tsv", rows)


def check_mirror_products(export):
    """Classify substitution at X and Y of each fixed parent drawing, with its mirror."""
    rows = []
    for kind in ("ether", "hydrocarbon"):
        values = {}
        for mirror in (False, True):
            for label in (None, 0, 1):
                for trans in (False, True):
                    sample = framed(family(4, kind, label), trans)
                    sites = [a for a in sample.mol.GetAtoms() if a.GetChiralTag() in (CW, CCW)]
                    assert len(sites) == (4 if kind == "ether" else 8)
                    if mirror:
                        # Reflection keeps an ordinary alkene's cis/trans pairing.
                        for atom in sites:
                            assert atom.InvertChirality()
                    value = standard_inchi(sample.mol)
                    assert value == standard_inchi(permute(sample).mol)
                    values[mirror, label, trans] = value
                    rows.append(dict(kind=kind, n=4, hand="mirror" if mirror else "original",
                                     hub_13C={None: "neither", 0: "X", 1: "Y"}[label],
                                     P0_P1="trans" if trans else "cis", standard_inchi=value,
                                     inchikey=Chem.InchiToInchiKey(value)))
            assert values[mirror, None, False] == values[mirror, None, True]
            for trans in (False, True):
                # Quarter-turn exchanges the hubs and reverses this named pairing.
                assert values[mirror, 0, trans] == values[mirror, 1, not trans]
                assert values[mirror, 0, trans] != values[mirror, 1, trans]
        parents = {values[mirror, None, False] for mirror in (False, True)}
        # Hold the pairing fixed while labeling either hub in each hand series.
        products = {values[mirror, hub, False] for mirror in (False, True) for hub in (0, 1)}
        assert len(parents) == 2 and len(products) == 4 and len(set(values.values())) == 6
        print(kind, "n=4 mirror control: 2 parent hands, 4 distinct hub-isotope products")
    save_table(export, "mirror-substitution.tsv", rows)


def coordinate_block(mol):
    """Export only 3D coordinates, constitution and isotope; clear V2000 stereo fields."""
    raw = Chem.Mol(mol)
    Chem.RemoveStereochemistry(raw)
    lines = Chem.MolToMolBlock(raw, includeStereo=False, forceV3000=False).splitlines()
    assert lines[3].endswith("V2000") and "3D" in lines[1]
    first_bond = 4 + raw.GetNumAtoms()
    for j in range(4, first_bond):
        lines[j] = lines[j][:39] + "  0" + lines[j][42:]
    for j in range(first_bond, first_bond + raw.GetNumBonds()):
        # In particular, the automatically generated double-bond code 3 would
        # explicitly instruct InChI to omit this focus as undefined stereo.
        lines[j] = lines[j][:9] + "  0" + lines[j][12:]
    return "\n".join(lines) + "\n"


def geometry_replay(export):
    """Constrain a starting pose, release all constraints, and transport the coordinates."""
    from alkene_pairing_action import analyze_pairing
    from rdkit.Chem import AllChem, rdMolTransforms as geom

    sample = family(8, "ether", 0)
    mol = Chem.AddHs(sample.mol)
    options = AllChem.ETKDGv3()
    options.randomSeed = 1006
    options.useRandomCoords = True
    options.maxIterations = 12
    assert AllChem.EmbedMolecule(mol, options) == 0
    properties = AllChem.MMFFGetMoleculeProperties(mol)
    x, y = sample.axis
    a, b, c, d = sample.ports
    torsions = [(a, x, y, b), (a, x, y, d), (c, x, y, b), (c, x, y, d)]

    def angles(m):
        return [geom.GetDihedralDeg(m.GetConformer(), *ts) for ts in torsions]

    trans = abs(angles(mol)[0]) > 90
    for strength in (5, 30, 100):
        ff = AllChem.MMFFGetMoleculeForceField(mol, properties)
        for ts, opposite in zip(torsions, (trans, not trans, not trans, trans), strict=True):
            target = 180 if opposite else 0
            ff.MMFFAddTorsionConstraint(*ts, False, target - 1, target + 1, strength)
        ff.Minimize(maxIts=800)
    # MMFFOptimizeMolecule creates a fresh, unconstrained force field.
    assert AllChem.MMFFOptimizeMolecule(mol, maxIters=2000) == 0

    # Transfer the same Cartesian pose through a rotation of the unlabeled
    # parent. The destination molecule retains the isotope on its first hub.
    parent = family(8)
    result = analyze_pairing(parent.mol, parent.mol.GetBondBetweenAtoms(x, y).GetIdx())
    quarter, = [act for act in result.actions if act.status == "witness" and act.image[a] == b]
    shifted = Chem.Mol(mol)
    for i, j in enumerate(quarter.image):
        shifted.GetConformer().SetAtomPosition(j, mol.GetConformer().GetAtomPosition(i))
    energies = []
    states = []
    records = []
    coordinate_ids = {None: set(), 0: set()}
    for pose in (mol, shifted):
        ts = angles(pose)
        assert max(min(abs(t), 180 - abs(t)) for t in ts) < 15
        assert [abs(t) > 90 for t in ts] == [abs(ts[0]) > 90, abs(ts[0]) < 90,
                                             abs(ts[0]) < 90, abs(ts[0]) > 90]
        chiral = Chem.Mol(pose)
        Chem.AssignAtomChiralTagsFromStructure(chiral, replaceExistingTags=True)
        assert all(pose.GetAtomWithIdx(v).GetChiralTag() == chiral.GetAtomWithIdx(v).GetChiralTag()
                   for v in sample.ports)
        energy = AllChem.MMFFGetMoleculeForceField(pose, properties).CalcEnergy()
        length = geom.GetBondLength(pose.GetConformer(), x, y)
        is_trans = abs(ts[0]) > 90
        states.append(is_trans)
        energies.append(energy)
        for label in (None, 0):
            source = Chem.Mol(pose)
            source.GetAtomWithIdx(x).SetIsotope(13 if label is not None else 0)
            block = coordinate_block(source)
            value, status, warning, _, _ = rdinchi.MolBlockToInchi(block)
            assert status == 0 and value == standard_inchi(framed(family(8, label=label), is_trans).mol), warning
            coordinate_ids[label].add(value)
            pairing = "trans" if is_trans else "cis"
            if export is not None and label is not None:
                (export / f"hub-13C-{pairing}.mol").write_text(block)
            records.append(dict(kind="ether", n=8, hub="13C" if label is not None else "C", P0_P1=pairing,
                                axis_length_A=f"{length:.4f}", dihedrals_deg=",".join(f"{t:.2f}" for t in ts),
                                MMFF94_kcal_per_mol=f"{energy:.4f}", standard_inchi=value,
                                inchikey=Chem.InchiToInchiKey(value)))
        print("13C ether n=8; dihedrals (degrees)", [round(t, 2) for t in ts],
              "C=C (angstrom)", round(length, 4), "MMFF94 (kcal/mol)", round(energy, 4))
    assert states[0] != states[1] and abs(energies[0] - energies[1]) < 1e-6
    assert len(coordinate_ids[None]) == 1 and len(coordinate_ids[0]) == 2
    save_table(export, "coordinate-checks.tsv", records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--geometry", action="store_true", help="also embed and relax the n=8 ether")
    parser.add_argument("--export", type=Path, help="also write both 3D isotope MOL files and identifier tables")
    options = parser.parse_args()
    if options.export is not None:
        options.export.mkdir(parents=True, exist_ok=True)
    all_rotations = expected_permutations(range(4))
    even_rotations = expected_permutations((0, 2))
    identity = expected_permutations((0,))
    for n in (1, 2, 4, 7):
        for kind in ("ether", "hydrocarbon"):
            base = family(n, kind)
            for label, group, count in [(None, all_rotations, 1),
                                        (base.axis[0], even_rotations, 2),
                                        (base.axis[1], even_rotations, 2),
                                        (base.ports[0], identity, 2)]:
                sample = family(n, kind, label)
                replay_rotations(sample, check_actions(sample, group, count))
                if n == 4:
                    for trans in (False, True):
                        check_actions(permute(framed(sample, trans)), group, count)
        check_actions(family(n, "symmetric"), expected_permutations(range(4), reflect=True), 1)

        # A hub mark removes odd rotations of an unoriented rim, but its
        # end-fixing reflections still interchange the two pairings.
        marked_control = family(n, "symmetric", 0)
        check_actions(marked_control, expected_permutations((0, 2), reflect=True), 1)

    print("Four rim lengths verified for C4, hub-labeled C2, port-labeled identity, D4 and its hub-labeled reflection control")
    check_inchi(options.export)
    check_mirror_products(options.export)
    if options.geometry or options.export is not None:
        geometry_replay(options.export)
    legacy = Chem.GetUseLegacyStereoPerception()
    try:
        print("RDKit", rdBase.rdkitVersion)
        diagnostics = []
        for perception in (True, False):
            Chem.SetUseLegacyStereoPerception(perception)
            for kind in ("ether", "hydrocarbon"):
                for label in (None, 0):
                    ring = family(4, kind, label)
                    rows = stock_readings(ring)
                    if rdBase.rdkitVersion == "2025.09.6":
                        assert all(row[0] is None for row in rows)
                        assert len({row[1] for row in rows}) == (1 if perception else 2)
                        states = [r[2] for r in rows]
                        assert states == (["STEREONONE"] * 2 if perception or kind == "ether"
                                          else ["STEREOCIS", "STEREOTRANS"])
                    for trans, (cip, text, reread) in zip((False, True), rows, strict=True):
                        diagnostics.append(dict(rdkit=rdBase.rdkitVersion, kind=kind, n=4,
                                                hub="13C" if label is not None else "C",
                                                perception="legacy" if perception else "modern",
                                                P0_P1="trans" if trans else "cis",
                                                focus_CIP=cip or "", smiles=text, reread_focus=reread))
                    print(kind, rdMolDescriptors.CalcMolFormula(ring.mol, separateIsotopes=True),
                          "legacy", perception, "hub isotope", label is not None,
                          "CIP", [r[0] for r in rows], "SMILES count", len({r[1] for r in rows}),
                          "reread focus", [r[2] for r in rows])
        save_table(options.export, "stock-readings.tsv", diagnostics)
    finally:
        Chem.SetUseLegacyStereoPerception(legacy)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
