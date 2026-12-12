"""Relative octahedral configurations on formal complexes with shared N–C–C–N bridges.

Two unlike metals use six parallel bridges. Each neighboring pair on a cyclic
array uses three. Metals are distinguished, all bridges in one bundle are
interchangeable, and the model records only ideal coordination-site frames.
No synthesis, embedded chain topology, or physical stability is assumed.
"""

from collections import Counter, defaultdict
from itertools import permutations, product
from pathlib import Path
import sys

from rdkit import Chem, rdBase
from rdkit.Chem import rdMolDescriptors

from check_coordination_observation_fibres import canonical, determinant, rotation_group, smiles
from check_tris_chelate_handedness import SITES, scores


P6 = tuple(permutations(range(6)))
P3 = tuple(permutations(range(3)))
O = rotation_group("OH")
# Exchange axial sites, leaving the equatorial plane fixed.
MIRROR = (5, 1, 2, 3, 4, 0)
TRANS = {frozenset(e) for e in ((0, 5), (1, 3), (2, 4))}
METALS = ("Co", "Rh", "Ir")


def compose(a, b):
    return tuple(a[i] for i in b)


def frame_catalog():
    # Orders list port labels in @OH1 site order. Group only proper rotations.
    orbit = {p: min(compose(p, r) for r in O) for p in P6}
    frames = sorted(set(orbit.values()))
    # Calibrate RDKit's stored integer in its bond-neighbor order against
    # isolated @OH1 charts with six distinguishable donors.
    codes = {canonical(smiles("OH", p), "OH"): p for p in frames}
    orders = {i: codes[canonical(smiles("OH", range(6), i), "OH")] for i in range(1, 31)}
    assert len(frames) == len(codes) == len(set(orders.values())) == 30
    return frames, {p: frames.index(rep) for p, rep in orbit.items()}, orders


def dimer_smiles(p):
    first = "[Co@OH1+3]<-1<-2<-3<-4<-5<-6."
    tracks = [f"<-NCCN{i+1}" for i in p]
    return first + "[Rh@OH1+3]" + "".join(f"({s})" for s in tracks[:-1]) + tracks[-1]


def triangle_smiles(frames, metals=METALS):
    parts = []
    for i, (metal, frame) in enumerate(zip(metals, frames, strict=True)):
        closures = "".join(f"<-%{10+6*i+t}" for t in frame)
        parts.append(f"[{metal}@OH1+3]{closures}")
    for i, j in product(range(3), range(3)):
        parts.append(f"N%{13+6*i+j}CCN%{10+6*((i+1)%3)+j}")
    return ".".join(parts)


def read_tracks(text, orders, metals):
    mol = Chem.MolFromSmiles(text)
    assert mol is not None and len(Chem.GetMolFrags(mol)) == 1
    centers = [a for a in mol.GetAtoms() if a.GetSymbol() in metals]
    centers.sort(key=lambda a: metals.index(a.GetSymbol()))
    assert [a.GetSymbol() for a in centers] == list(metals)
    metal_ids = {a.GetIdx() for a in centers}
    n = len(metals)
    assert mol.GetNumAtoms() == n*13 and Chem.GetFormalCharge(mol) == 3*n
    assert sum(b.GetBondType() == Chem.BondType.DATIVE for b in mol.GetBonds()) == 6*n
    assert rdMolDescriptors.CalcNumHeavyAtoms(mol) == mol.GetNumAtoms()
    ports, mate = [], {}
    for center in centers:
        assert center.GetChiralTag() == Chem.ChiralType.CHI_OCTAHEDRAL
        neighbors = [a.GetIdx() for a in center.GetNeighbors()]
        assert len(neighbors) == 6
        ordered = compose(neighbors, orders[center.GetIntProp("_chiralPermutation")])
        ports.append(ordered)
        for donor in ordered:
            prev, curr = center.GetIdx(), donor
            edge = mol.GetBondBetweenAtoms(prev, curr)
            assert edge.GetBeginAtomIdx() == donor and edge.GetBondType() == Chem.BondType.DATIVE
            for z in ("N", "C", "C", "N"):
                atom = mol.GetAtomWithIdx(curr)
                assert atom.GetSymbol() == z
                nxt, = [a.GetIdx() for a in atom.GetNeighbors() if a.GetIdx() != prev]
                prev, curr = curr, nxt
            assert curr != center.GetIdx() and curr in metal_ids
            mate[donor] = prev
    assert all(mate[b] == a for a, b in mate.items())
    return ports, mate, Chem.MolToSmiles(mol)


def relative_invariant(p):
    common = len(TRANS & {frozenset(p[i] for i in e) for e in TRANS})
    if common == 3:
        return common, determinant(*(SITES[i] for i in p[:3]))
    if common == 1:
        return (common,)
    assert common == 0
    # The opposite site's three trans pairs become three disjoint cis
    # pairs at this site. Read the handedness in both directions.
    hands = []
    for order in (p, tuple(p.index(i) for i in range(6))):
        transported = [tuple(SITES[order[i]] for i in sorted(e)) for e in TRANS]
        h, lines = scores(transported)
        assert abs(h) == 108 and lines == (h // 27,) * 3
        hands.append(h // 108)
    return (common, *hands)


def check_dimer(orders, molecular_key):
    classes = {}
    for p in P6:
        if p not in classes:
            for g, h in product(O, repeat=2):
                classes[compose(g, compose(p, h))] = p
    reps = sorted(set(classes.values()))
    assert len(reps) == 7
    sizes = Counter(classes.values())
    summaries = []
    canonical_by_class = defaultdict(set)
    keys, invariants = {}, {}
    for p in P6:
        invariant = relative_invariant(p)
        assert invariants.setdefault(classes[p], invariant) == invariant
        text = dimer_smiles(p)
        ports, mate, canonical_text = read_tracks(text, orders, METALS[:2])
        reread, again_mate, again_text = read_tracks(canonical_text, orders, METALS[:2])
        assert again_text == canonical_text
        for (left, right), opposite in [(ports, mate), (reread, again_mate)]:
            match = tuple(left.index(opposite[d]) for d in right)
            assert classes[match] == classes[p]
        canonical_by_class[classes[p]].add(canonical_text)
        key = molecular_key(text)
        assert keys.setdefault(classes[p], key) == key
    for p in reps:
        shared = len(TRANS & {frozenset(p[i] for i in e) for e in TRANS})
        mirror = classes[compose(MIRROR, compose(p, MIRROR))]
        summaries.append((shared, sizes[p], mirror == p))
        assert all(molecular_key(s) == keys[p] for s in canonical_by_class[p])
    assert len(set(keys.values())) == len(set(invariants.values())) == 7
    assert Counter(summaries) == {(3, 24, True): 2, (1, 288, True): 1, (0, 96, False): 4}
    counts = sorted(map(len, canonical_by_class.values()))
    assert counts == [1, 1, 4, 4, 4, 4, 12] and len(set.union(*canonical_by_class.values())) == sum(counts)
    print(f"Six bridges: 720/720 inputs and rereads; 7 coupled classes, 3 mirror-fixed, "
          f"2 mirror pairs. RDKit canonical strings per class {counts}.")


def actions(frames, frame_id):
    # Each bundle permutation acts at both adjacent metals. A center sees two
    # permutations of three labels; its frame is quotiented by proper rotations.
    table = {}
    for l, r in product(range(6), repeat=2):
        labels = P3[l] + tuple(x + 3 for x in P3[r])
        table[l, r] = [frame_id[compose(labels, f)] for f in frames]
    mirror = [frame_id[compose(f, MIRROR)] for f in frames]
    return table, mirror


def check_transfer(table, mirror):
    # Class reps in S3: identity, a transposition, a 3-cycle.
    reps = [P3.index(x) for x in ((0, 1, 2), (1, 0, 2), (1, 2, 0))]
    identity = list(range(30))
    for hand, expected in [(identity, ((30, 0, 0), (0, 2, 0), (0, 0, 6))),
                           (mirror, ((0, 6, 0), (6, 4, 0), (0, 0, 0)))]:
        fixed = tuple(tuple(sum(f == hand[g] for f, g in enumerate(table[a, b]))
                            for b in reps) for a in reps)
        assert fixed == expected
    # Weight each column by the corresponding class size / 6. The two
    # matrices then have eigenvalues (5,1,2) and (3,-1,0), respectively.


def triangle_id(ports, mate, frame_id, quotient):
    # The common track names are arbitrary but must match across both ends.
    by_port = {}
    for i, ns in enumerate(ports):
        outgoing = sorted(v for v in ns if mate[v] in ports[(i+1) % 3])
        assert len(outgoing) == 3
        for j, v in enumerate(outgoing):
            by_port[v], by_port[mate[v]] = j+3, j
    return quotient[tuple(frame_id[tuple(by_port[v] for v in ns)] for ns in ports)]


def check_identical_triangle(frames, frame_id, orders, molecular_key, quotient, reps, mirror):
    # A cycle reflection exchanges adjacent three-port bundles at every
    # center. It transports the frame without applying a spatial mirror.
    swap = [frame_id[compose((3, 4, 5, 0, 1, 2), f)] for f in frames]

    def dihedral(triple):
        for shift in range(3):
            yield quotient[tuple(triple[(shift+i) % 3] for i in range(3))]
            yield quotient[tuple(swap[triple[(shift-i) % 3]] for i in range(3))]

    unindexed = {t: min(dihedral(t)) for t in reps}
    fixed = Counter()
    mirror_fixed = Counter()
    keys = {}
    metals = ("Co",) * 3
    for t in reps:
        image = quotient[tuple(mirror[i] for i in t)]
        fixed.update(i for i, v in enumerate(dihedral(t)) if v == t)
        mirror_fixed.update(i for i, v in enumerate(dihedral(image)) if v == t)
        text = triangle_smiles([frames[i] for i in t], metals)
        ports, mate, canonical_text = read_tracks(text, orders, metals)
        again, again_mate, _ = read_tracks(canonical_text, orders, metals)
        for ns, opposite in [(ports, mate), (again, again_mate)]:
            assert unindexed[triangle_id(ns, opposite, frame_id, quotient)] == unindexed[t]
        key = molecular_key(text)
        assert molecular_key(canonical_text) == keys.setdefault(unindexed[t], key) == key
    assert [fixed[i] for i in range(6)] == [134, 40, 8, 40, 8, 40]
    assert [mirror_fixed[i] for i in range(6)] == [26, 8, 2, 8, 2, 8]
    assert len(keys) == len(set(keys.values())) == sum(fixed.values()) // 6 == 45
    assert sum(unindexed[quotient[tuple(mirror[i] for i in t)]] == t for t in keys) == 9
    print("Three identical Co centers: 134 molecular representatives yield 45 classes, "
          "9 mirror-fixed and 18 mirror pairs.")


def check_triangle(frames, frame_id, orders, molecular_key):
    table, mirror = actions(frames, frame_id)
    check_transfer(table, mirror)
    quotient = {}
    for triple in product(range(30), repeat=3):
        if triple not in quotient:
            for a, b, c in product(range(6), repeat=3):
                moved = (table[c, a][triple[0]], table[a, b][triple[1]], table[b, c][triple[2]])
                quotient[moved] = triple
    reps = sorted(set(quotient.values()))
    achiral = sum(quotient[tuple(mirror[i] for i in triple)] == triple for triple in reps)
    assert len(quotient) == 27000 and len(reps) == 5**3 + 2**3 + 1 == 134
    assert achiral == 3**3 - 1 == 26
    keys = set()
    for triple in reps:
        text = triangle_smiles([frames[i] for i in triple])
        ports, mate, canonical_text = read_tracks(text, orders, METALS)
        assert triangle_id(ports, mate, frame_id, quotient) == triple
        again, again_mate, _ = read_tracks(canonical_text, orders, METALS)
        assert triangle_id(again, again_mate, frame_id, quotient) == triple
        key = molecular_key(text)
        assert molecular_key(canonical_text) == key
        keys.add(key)
    assert len(keys) == 134
    check_identical_triangle(frames, frame_id, orders, molecular_key, quotient, reps, mirror)
    print("Triple bridges around Co/Rh/Ir: 27000 indexed assignments give 134 classes; "
          "all 134 molecular representatives reread, 26 mirror-fixed and 54 mirror pairs.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
    from stereo_frame_key import molecular_key

    print(f"RDKit {rdBase.rdkitVersion}")
    frames, frame_id, orders = frame_catalog()
    check_dimer(orders, molecular_key)
    check_triangle(frames, frame_id, orders, molecular_key)


if __name__ == "__main__":
    main()
