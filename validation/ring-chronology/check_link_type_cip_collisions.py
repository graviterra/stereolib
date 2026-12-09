"""Count inequivalent isotope-labelled configurations erased by canonical SMILES and InChI.

Each 32-membered ring has exactly one 13C, immediately adjacent to its alkene
hub. The underlying isotope-labelled graph is the same for every placement by
a rooted cycle reversal on either ring. Before comparing isotope masses the
arms at each hub are tied by symmetry. Sequence Rule 2 therefore gives priority
to the arm starting at 13C. Same-side priority arms give Z, opposite arms E.

Orient each cycle from its hub toward the 13C. The ordinary oriented Jones
polynomial of this pair is invariant under any isotope- and hub-preserving
ambient isotopy, including exchange of the cycles. Distinct answers prove
inequivalence even after forgetting the local alkene geometry. Roots must
remain identifiable (by the bridge, a carbonyl, or explicit markings).
The polynomial is not assumed to be a complete link invariant.
"""

import random
import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_link_polynomial import bracket
from alkene_ring_linking import crossing_sum, read, rings, same_side
from check_alkene_link_types import BRACKETS, DATA, VIEWS
from check_alkene_ring_linking import mirror
from ring_link_diagram import exact_diagram, molecular_polygons

PARENTS = ("free-32", "hopf-32", "solomon-32", "whitehead-32")
KEYS = {
    "E": "CAERHVHQSUCWRX-CUWCOQHDSA-N",
    "Z": "CAERHVHQSUCWRX-BNHULXQISA-N",
}


def signature(m, view, name, reflected):
    xyz, cycles, (p, q) = molecular_polygons(m)
    directed = []
    for cycle in cycles:
        (label,) = (i for i in cycle if m.GetAtomWithIdx(i).GetIsotope() == 13)
        assert label in (cycle[1], cycle[-1])
        directed.append(cycle if label == cycle[1] else (cycle[0], *cycle[:0:-1]))
    a, b = directed
    label = "Z" if same_side(xyz, a, b) else "E"
    # Clear inherited coordinate perception, including explicit/implicit bond directions.
    Chem.RemoveStereochemistry(m)
    Chem.AssignStereochemistryFrom3D(m)
    rdCIPLabeler.AssignCIPLabels(m)
    assert m.GetBondBetweenAtoms(p, q).GetProp("_CIPCode") == label
    assert sum(bnd.HasProp("_CIPCode") for bnd in m.GetBonds()) == 1
    assert all(not atom.HasProp("_CIPCode") for atom in m.GetAtoms())
    lk = crossing_sum(tuple(xyz[i] for i in a), tuple(xyz[i] for i in b), (1, 2)) // 2
    assert read(m).signed_link == (lk if label == "Z" else -lk)

    words = exact_diagram(xyz, directed, view)
    unoriented = BRACKETS[name]
    if reflected:
        unoriented = {-power: c for power, c in unoriented.items()}
    assert bracket(words) == unoriented
    # Total-writhe normalization differs from self-writhe normalization by
    # (-A^3)^(-2*lk). This checks both the independently computed crossing
    # number and the isotope orientation used for the polynomial state sum.
    oriented = bracket(words, oriented=True)
    assert oriented == {power - 6 * lk: c for power, c in unoriented.items()}
    smi = Chem.MolToSmiles(m, isomericSmiles=True)
    assert smi.count("[13CH2]") == 2
    inchi = Chem.MolToInchi(m)
    key = Chem.InchiToInchiKey(inchi)
    assert key == KEYS[label]
    return (
        label,
        (lk, tuple(sorted(unoriented.items()))),
        tuple(sorted(oriented.items())),
        (smi, inchi),
    )


def loaded(tag, use_xyz):
    path = DATA / (tag + ".sdf")
    source = Chem.SDMolSupplier(str(path), removeHs=False)[0]
    if use_xyz:
        xyz = Chem.MolFromXYZFile(str(path.with_suffix(".xyz")))
        assert [a.GetAtomicNum() for a in source.GetAtoms()] == [
            a.GetAtomicNum() for a in xyz.GetAtoms()
        ]
        source.RemoveAllConformers()
        source.AddConformer(xyz.GetConformer())
    m = Chem.RemoveHs(source)
    assert m.GetNumAtoms() == 64 and all(
        a.GetAtomicNum() == 6 and not a.GetIsotope() for a in m.GetAtoms()
    )
    return m


def main():
    ids, signatures, jones, by_parent = (defaultdict(set) for _ in range(4))
    samples = Counter()
    neutral_graph = set()
    for use_xyz, tag in product((False, True), PARENTS):
        source = loaded(tag, use_xyz)
        name, view, _ = VIEWS[tag]
        for reflected in (False, True):
            m = mirror(source) if reflected else source
            d = (-view[0], *view[1:]) if reflected else view
            l, r = rings(m)
            for i, j in product((1, -1), repeat=2):
                tracer = Chem.Mol(m)
                for idx in (l[i], r[j]):
                    tracer.GetAtomWithIdx(idx).SetIsotope(13)
                ans = signature(tracer, d, name, reflected)
                label, sig, poly, identifiers = ans
                samples[label] += 1
                ids[label].add(identifiers)
                signatures[label].add(sig)
                jones[label].add(poly)
                by_parent[tag].add(poly)
                for seed in (19, 107):
                    order = list(range(tracer.GetNumAtoms()))
                    random.Random(seed).shuffle(order)
                    assert (
                        signature(Chem.RenumberAtoms(tracer, order), d, name, reflected)
                        == ans
                    )
                Chem.RemoveStereochemistry(tracer)
                neutral_graph.add(Chem.MolToSmiles(tracer, isomericSmiles=True))
    assert len(neutral_graph) == 1
    assert samples == {"E": 32, "Z": 32}
    for label in ("E", "Z"):
        assert len(signatures[label]) == len(jones[label]) == 7
        ((smi, inchi),) = ids[label]
        # Both identifier formats recover the computed E/Z and both tracers
        # from strings alone, with no conformer or stereochemical fallback.
        for regenerated in (Chem.MolFromSmiles(smi), Chem.MolFromInchi(inchi)):
            assert sum(a.GetIsotope() == 13 for a in regenerated.GetAtoms()) == 2
            rdCIPLabeler.AssignCIPLabels(regenerated)
            (bond,) = [
                b
                for b in regenerated.GetBonds()
                if b.GetBondType() == Chem.BondType.DOUBLE
            ]
            assert bond.GetProp("_CIPCode") == label
            assert (
                Chem.MolToSmiles(regenerated) == smi
                and Chem.MolToInchi(regenerated) == inchi
            )
        print(
            f"{label}: seven isotope-directed Jones polynomials, one isomeric SMILES and {KEYS[label]}"
        )
    ((s_e, i_e),), ((s_z, i_z),) = ids["E"], ids["Z"]
    assert s_e != s_z and i_e != i_z
    assert {tag: len(by_parent[tag]) for tag in PARENTS} == dict(
        zip(PARENTS, (1, 2, 4, 2), strict=True)
    )
    assert len(jones["E"] | jones["Z"]) == 9
    print(
        f"RDKit {rdBase.rdkitVersion}. One isotope constitution, 14 (E/Z, Jones) signatures, 9 distinct Jones polynomials."
    )
    print(
        "64 labelled SDF/XYZ cases, each replayed under two atom permutations; both identifier round-trips passed."
    )


if __name__ == "__main__":
    main()
