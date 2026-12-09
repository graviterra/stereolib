"""Compare full molecular graph orbits, isotope-resolved text, and quantum geometries."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdDetermineBonds

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from theta_alkene_stereo import canonical, read_geometry, read_tracer, skeleton, tracer_smiles

DATA = ROOT / "docs/papers/data/alkene-theta"
LENGTHS = ((3, 4), (4, 4), (5, 4))
KEYS = {"000": "CKFZIKOO", "001": "KLJGXQDT", "010": "BVFWMAEU", "011": "RYFFNZHP"}


def network(vertices, edges, lengths):
    m = Chem.RWMol()
    for _ in range(2 * vertices + 2 * len(edges)):
        m.AddAtom(Chem.Atom(6))
    ends = []
    for i, edge in enumerate(edges):
        p = 2 * vertices + 2*i
        m.AddBond(p, p+1, Chem.BondType.DOUBLE)
        pair = []
        for side, v in enumerate(edge):
            neighbors = []
            for j in (0, 1):
                arm = [2*v+j] + [m.AddAtom(Chem.Atom(6)) for _ in range(lengths[i][side]-1)] + [p+side]
                for a, b in zip(arm, arm[1:]):
                    m.AddBond(a, b, Chem.BondType.SINGLE)
                neighbors.append(arm[-2])
            pair.append(neighbors)
        ends.append(pair)
    mol = m.GetMol()
    Chem.SanitizeMol(mol)
    return mol, ends


def graph_orbits(vertices, edges, lengths):
    mol, arms = network(vertices, edges, lengths)
    axes = [(2*vertices+2*i, 2*vertices+2*i+1) for i in range(len(edges))]
    ids = {frozenset(pair): i for i, pair in enumerate(axes)}
    carrier = {end: ns for pair, groups in zip(axes, arms) for end, ns in zip(pair, groups)}
    permutations = mol.GetSubstructMatches(mol, uniquify=False, maxMatches=10000)
    assert len(permutations) < 10000
    actions = set()
    for perm in permutations:
        action = []
        for p, q in axes:
            u, v = perm[p], perm[q]
            cross = (perm[carrier[p][0]] != carrier[u][0]) ^ (perm[carrier[q][0]] != carrier[v][0])
            action.append((ids[frozenset((u, v))], cross))
        actions.add(tuple(action))
    pending = set(product(range(2), repeat=len(edges)))
    sizes = []
    while pending:
        word = next(iter(pending))
        orbit = set()
        for action in actions:
            w = [0]*len(edges)
            for bit, (dest, cross) in zip(word, action):
                w[dest] = bit ^ cross
            orbit.add(tuple(w))
        assert orbit <= pending
        pending -= orbit
        sizes.append(len(orbit))
    return sorted(sizes)


def configure(base, arms, hands, bits, marks=()):
    m = Chem.Mol(base)
    for idx in marks:
        m.GetAtomWithIdx(idx).SetIsotope(13)
    for i, h in enumerate(hands):
        m.GetAtomWithIdx(i).SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CCW if h
                                         else Chem.ChiralType.CHI_TETRAHEDRAL_CW)
    for i, ((left, right), bit) in enumerate(zip(arms, bits)):
        bond = m.GetBondBetweenAtoms(4+2*i, 5+2*i)
        bond.SetStereoAtoms(left[0], right[0])
        bond.SetStereo(Chem.BondStereo.STEREOTRANS if bit else Chem.BondStereo.STEREOCIS)
    Chem.SetDoubleBondNeighborDirections(m)
    return m


def check_partial_labels():
    # Six distinguishable alkene edges of K4. For every possible observed E/Z
    # vector, independently count the parent classes compatible with it.
    edges = list(combinations(range(4), 2))
    switches = list(product(range(2), repeat=4))
    classes = {}
    for word in product(range(2), repeat=6):
        classes[word] = min(tuple(b ^ s[u] ^ s[v] for b, (u, v) in zip(word, edges)) for s in switches)
    for size in range(5):
        for marks in combinations(range(4), size):
            observed = defaultdict(set)
            for word, state in classes.items():
                reading = tuple(b for b, (u, v) in zip(word, edges) if u in marks and v in marks)
                observed[reading].add(state)
            expected = (8, 8, 8, 4, 1)[size]
            assert all(len(compatible) == expected for compatible in observed.values())


def check_classes():
    theta = [(0, 1)]*3
    tetrahedron = list(combinations(range(4), 2))
    assert graph_orbits(2, theta, LENGTHS) == [2]*4
    assert graph_orbits(2, theta, [(2, 2)]*3) == [2, 6]
    assert graph_orbits(4, tetrahedron, [(i+2, 2) for i in range(6)]) == [8]*8
    assert graph_orbits(4, tetrahedron, [(2, 2)]*6) == [8, 8, 48]

    base, arms = network(2, theta, LENGTHS)
    classes = Counter()
    outputs = defaultdict(set)
    for hands in product(range(2), repeat=4):
        for bits in product(range(2), repeat=3):
            expected = canonical(LENGTHS, hands, bits)
            classes[expected] += 1
            m = configure(base, arms, hands, bits)
            rdCIPLabeler.AssignCIPLabels(m)
            if hands[0] == hands[1] and hands[2] == hands[3]:
                assert all(not b.HasProp("_CIPCode") for b in m.GetBonds()
                           if b.GetBondType() == Chem.BondType.DOUBLE)
            outputs[expected].add(Chem.MolToSmiles(m))
            for marks in product((0, 1), (2, 3)):
                labelled = configure(base, arms, hands, bits, marks)
                text = Chem.MolToSmiles(labelled)
                parsed = Chem.MolFromSmiles(text)
                assert parsed.GetNumConformers() == 0 and read_tracer(parsed) == expected, (hands, bits, marks)
    assert sorted(classes.values()) == [2]*16 + [4]*24
    assert sum(state.mirror() == state for state in classes) == 8
    strings = set.union(*outputs.values())
    assert len(strings) == 16
    assert all(len(values) == 1 for values in outputs.values())
    print(f"{len(classes)} configurations, {len(strings)} unlabelled SMILES, 512 tracer round trips")


def check_physical():
    rng = Random(1986)
    strings, tracers = set(), set()
    for name, key in KEYS.items():
        sdf = DATA / f"{name}.sdf"
        mol = Chem.SDMolSupplier(str(sdf), removeHs=False)[0]
        xyz = Chem.MolFromXYZFile(str(sdf.with_suffix(".xyz")))
        rdDetermineBonds.DetermineConnectivity(xyz)
        def edges(m):
            return {tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in m.GetBonds()}
        assert edges(xyz) == edges(mol)
        assert [a.GetSymbol() for a in xyz.GetAtoms()] == [a.GetSymbol() for a in mol.GetAtoms()]
        expected = canonical(LENGTHS, (1, 1, 0, 0), tuple(map(int, name)))
        assert read_geometry(mol) == expected
        mol.RemoveAllConformers()
        mol.AddConformer(xyz.GetConformer())
        Chem.RemoveStereochemistry(mol)
        Chem.AssignStereochemistryFrom3D(mol)
        assert read_geometry(mol) == expected
        assert Chem.MolToInchiKey(mol) == f"HRBADUQETDAUNC-{key}SA-N"
        rdCIPLabeler.AssignCIPLabels(mol)
        assert all(not b.HasProp("_CIPCode") for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
        strings.add(Chem.MolToSmiles(Chem.RemoveHs(mol)))
        tracer = tracer_smiles(mol)
        tracers.add(tracer)
        for _ in range(8):
            idx = list(range(mol.GetNumAtoms()))
            rng.shuffle(idx)
            shuffled = Chem.RenumberAtoms(mol, idx)
            assert read_geometry(shuffled) == expected and tracer_smiles(shuffled) == tracer
        spectrum = [s.split() for s in sdf.with_suffix(".vibspectrum").read_text().splitlines()
                    if s.strip() and s.strip()[0].isdigit()]
        assert len(spectrum) == 3 * mol.GetNumAtoms()
        assert sum(r[-1] == "-" and abs(float(r[1])) < .01 for r in spectrum) == 6
        assert all(float(r[2]) > 0 for r in spectrum if r[-1] != "-")
        orders = {tuple(sorted((int(i)-1, int(j)-1))): float(w) for i,j,w in
                  (s.split() for s in sdf.with_suffix(".wbo").read_text().splitlines())}
        assert set(orders) == edges(mol)
        assert all(orders[tuple(sorted(axis))] > 1.7 for axis in skeleton(mol).axes)
    assert len(strings) == 1 and len(tracers) == 4
    print("Four GFN2-xTB minima, one ordinary SMILES, four distinct tracer encodings")


if __name__ == "__main__":
    print("RDKit", rdBase.rdkitVersion)
    check_physical()
    check_partial_labels()
    check_classes()
