"""Replay the deposited optimized models, their link diagrams and their mirror controls."""
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_link_polynomial import bracket
from alkene_ring_linking import read as read_alkene, same_side
from linked_diol_stereo import read as read_diol, rings_and_oxygens
from ring_link_diagram import canonical, conway, exact_diagram, molecular_polygons, orientations, references
from check_alkene_ring_linking import DATA as EARLIER, check_labels, check_wbo, identifiers, mirror, quantum

DATA = ROOT / "docs/papers/data/alkene-link-types"
# These are viewing directions for checking each polygon pair after removing the bridge.
# The regularity and every crossing are recomputed using integer geometry.
VIEWS = {
    "free-32": ("unlink", (0, -1, 1), 0),
    "hopf-32": ("Hopf", (0, 1, 1), -1),
    "hopf-min-32": ("Hopf", (0, 1, 1), -1),
    "solomon-32": ("Solomon", (-1, -1, 2), -2),
    "whitehead-32": ("Whitehead", (1, 0, 1), 0),
    "whitehead-min-32": ("Whitehead", (1, 0, 1), 0),
    "whitehead-second-32": ("Whitehead", (1, 0, 1), 0),
    "whitehead-ketones-32": ("Whitehead", (2, 0, 1), None),
    "solomon-24": ("Solomon", (0, 0, 1), -2),
    "syn-diol-16": ("Hopf", (-1, -1, 0), 1),
    "anti-diol-16": ("Hopf", (-1, 1, 0), -1),
}
BRACKETS = {
    "unlink": {-2: -1, 2: -1},
    "Hopf": {-4: -1, 4: -1},
    "Solomon": {-10: -1, -6: 1, -2: -1, 6: -1},
    "Whitehead": {-14: 1, -10: -2, -6: 1, -2: -2, 2: 1, 6: -1},
}
CONWAY = {
    "unlink": {(0,)}, "Hopf": {(0, -1), (0, 1)},
    "Solomon": {(0, -2), (0, 2, 0, 1)}, "Whitehead": {(0, 0, 0, -1)},
}
# One extra entry in xTB's WBO output (atom labels C49 and H68). RDKit's
# reconstruction from XYZ must still reproduce exactly the two ketone graphs.
CONTACT = (48, 67, 0.113917054193546, 1.6402692419929097)
NONPOSITIVE = {
    "whitehead-32": (((7, -28.54),), 1),
    "hopf-32": (((7, -6.48), (8, -0.94)), 0),
}


def diagram(mol, label, view):
    if "diol" in label:
        left, right, _, _ = rings_and_oxygens(mol)
        xyz = tuple(tuple(round(float(v)*1_000_000) for v in row)
                    for row in mol.GetConformer().GetPositions())
        cycles = (left, right)
    else:
        xyz, cycles, _ = molecular_polygons(mol)
    n = int(label.rsplit("-", 1)[1])
    assert tuple(map(len, cycles)) == (n, n)
    return exact_diagram(xyz, cycles, view)


def check_model(mol, label):
    name, view, signed = VIEWS[label]
    n = int(label.rsplit("-", 1)[1])
    oxygen = "ketones" in label or "diol" in label
    hydrogens = 4*n - (2 if "diol" in label else 4)
    assert rdMolDescriptors.CalcMolFormula(mol) == f"C{2*n}H{hydrogens}" + ("O2" if oxygen else "")
    assert len(Chem.GetMolFrags(mol)) == (2 if "ketones" in label else 1)
    original_ids = identifiers(mol)
    for reflected in (False, True):
        m = mirror(mol) if reflected else mol
        assert identifiers(m) == original_ids
        d = (-view[0], view[1], view[2]) if reflected else view
        words = diagram(m, label, d)
        assert references()[canonical(words)] == name
        polys = CONWAY[name]
        expected = BRACKETS[name]
        if reflected:
            polys = {tuple(a*(-1)**i for i, a in enumerate(p)) for p in polys}
            expected = {-k: v for k, v in expected.items()}
        assert {conway(w) for w in orientations(words)} == polys
        for w in orientations(words):
            assert bracket(w) == bracket(w[::-1]) == expected
        if signed is not None:
            reader = read_diol if "diol" in label else read_alkene
            assert reader(m).signed_link == (-signed if reflected else signed)
    return original_ids


def check_contact_rejections(mol, path):
    orders = {tuple(sorted((int(i)-1, int(j)-1))): float(w) for i, j, w in
              (line.split() for line in path.with_suffix(".wbo").read_text().splitlines())}
    i, j, w, distance = CONTACT
    assert [mol.GetAtomWithIdx(k).GetSymbol() for k in (i,j)] == ["C", "H"]
    fragment = {k: f for f, atoms in enumerate(Chem.GetMolFrags(mol)) for k in atoms}
    # C49 and H68 belong to different ketone molecules.
    assert mol.GetBondBetweenAtoms(i, j) is None
    assert fragment[i] != fragment[j]
    absent = orders.copy()
    del absent[i, j]
    missing_bond = orders.copy()
    del missing_bond[next(pair for pair in orders if pair != (i,j))]
    for values, allowance in ((orders, None), (absent, CONTACT), (missing_bond, CONTACT),
                              (orders, (i, j, w+0.01, distance)),
                              (orders, (i, j, w, distance+0.01)),
                              (orders, (i, j+1, w, distance))):
        try:
            check_wbo(mol, values, allowance)
        except AssertionError:
            continue
        raise AssertionError(f"incorrect weak-contact exception accepted for {allowance}")


def check_isotope_matrix(mol):
    """Certify the same local stereo graph for every corresponding carbon isotope mask.

    Match hub and traversal position with a same-side first pair of arms. The
    carbon graph with its hydrogen counts, bond orders and sole carrier matching
    is an explicit common representation. Adding any corresponding carbon isotope
    labels preserves this isomorphism. As a software cross-check, replay 31² CIP calls.
    """
    xyz, (p, q), _ = molecular_polygons(mol)
    if not same_side(xyz, p, q):
        q = (q[0], *q[:0:-1])
    assert same_side(xyz, p, q)
    joint = read_alkene(mol).signed_link
    # check_labels asserts the predicted E/Z/absent value at *each* matrix position.
    # A label exactly halfway round a ring leaves its two arms equivalent.
    counts = check_labels(mol, p, q, joint, joint, True)
    assert counts == {"E": 450, "Z": 450, None: 61}
    position = {i: (ring, k) for ring, cycle in enumerate((p,q)) for k,i in enumerate(cycle)}
    atoms, bonds = {}, {}
    for atom in mol.GetAtoms():
        assert atom.GetFormalCharge() == atom.GetNumRadicalElectrons() == atom.GetIsotope() == 0
        i = atom.GetIdx()
        if i not in position:
            assert atom.GetAtomicNum() == 1 and atom.GetDegree() == 1 and atom.GetNeighbors()[0].GetIdx() in position
            continue
        h = sum(a.GetAtomicNum() == 1 for a in atom.GetNeighbors())
        assert atom.GetAtomicNum() == 6 and h == (0 if position[i][1] == 0 else 2)
        atoms[position[i]] = h
    for bond in mol.GetBonds():
        i,j = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        if i in position and j in position:
            bonds[tuple(sorted((position[i], position[j])))] = bond.GetBondTypeAsDouble()
        else:
            assert bond.GetBondTypeAsDouble() == 1.
    # The {+,+} arm pair is geometrically checked above, fixing all four local pairings.
    return atoms, bonds


def main():
    identifiers_by_label = {}
    isotope_graphs = {}
    observed_parent_signatures = set()
    parents = ("free-32", "hopf-32", "solomon-32", "whitehead-32")
    successors = ("whitehead-min-32", "whitehead-second-32", "hopf-min-32")
    for label in VIEWS:
        path = DATA / f"{label}.sdf"
        allowance = CONTACT if label == "whitehead-ketones-32" else None
        modes, significant = NONPOSITIVE.get(label, ((), 0))
        full = quantum(path, extra_contact=allowance, nonpositive_modes=modes, reported_imaginary=significant)
        rounded = Chem.SDMolSupplier(str(path), removeHs=False)[0]
        identifiers_by_label[label] = check_model(full, label)
        assert check_model(rounded, label) == identifiers_by_label[label]
        if label in parents + successors:
            isotope_graphs[label] = check_isotope_matrix(full)
            view = VIEWS[label][1]
            for m, d in ((full, view), (mirror(full), (-view[0], view[1], view[2]))):
                polynomial = bracket(diagram(m, label, d))
                observed_parent_signatures.add((read_alkene(m).signed_link, tuple(sorted(polynomial.items()))))
        if allowance is not None:
            check_contact_rejections(full, path)
        print(label, VIEWS[label][0], "internal nonpositive modes", modes, flush=True)
    assert len({identifiers_by_label[tag] for tag in parents + successors}) == 1
    assert all(isotope_graphs[tag] == isotope_graphs[parents[0]] for tag in parents + successors)
    assert len(observed_parent_signatures) == 7
    assert len({tuple(BRACKETS[VIEWS[tag][0]].items()) for tag in parents}) == 4
    assert identifiers_by_label["syn-diol-16"] == identifiers_by_label["anti-diol-16"]
    for earlier in ("free-24", "linked-24"):
        m = Chem.SDMolSupplier(str(EARLIER / f"{earlier}.sdf"), removeHs=False)[0]
        assert identifiers_by_label["solomon-24"] == identifiers(m)
    key = Chem.InchiToInchiKey(identifiers_by_label["free-32"][1])
    print(f"Seven signatures share the C64H124 InChIKey {key}.")
    print(f"All {len(isotope_graphs)} aligned isotope matrices agree across 961 position pairs each.")
    print(f"All {len(VIEWS)} optimized models, mirrors, polynomials and graph identifiers passed.")


if __name__ == "__main__":
    main()
