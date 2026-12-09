"""Check the E and Z identifier collisions on four strictly positive-Hessian C64H124 parents.

Only unlabelled input geometries have the deposited GFN2-xTB Hessians. The isotope
experiment transfers coordinates and recomputes conventional CIP and link polynomials.
"""
from collections import defaultdict
from itertools import product

from rdkit import Chem

from check_alkene_link_types import DATA, VIEWS
from check_alkene_ring_linking import mirror, quantum
from check_link_type_cip_collisions import KEYS, signature
from alkene_ring_linking import rings


def check_positive_collisions(parents):
    assert len(parents) == 4 and {VIEWS[t][0] for t in parents} == {"unlink", "Hopf", "Solomon", "Whitehead"}
    ids, invariants, polynomials = (defaultdict(set) for _ in range(3))
    samples = defaultdict(int)
    for tag in parents:
        # The strict defaults reject even one negative or zero internal frequency.
        source = Chem.RemoveHs(quantum(DATA / f"{tag}.sdf"))
        name, view, _ = VIEWS[tag]
        for reflected in (False, True):
            m = mirror(source) if reflected else source
            v = (-view[0], *view[1:]) if reflected else view
            a, b = rings(m)
            for i, j in product((1, -1), repeat=2):
                labelled = Chem.Mol(m)
                for atom in (a[i], b[j]):
                    labelled.GetAtomWithIdx(atom).SetIsotope(13)
                label, inv, poly, graph_ids = signature(labelled, v, name, reflected)
                ids[label].add(graph_ids)
                invariants[label].add(inv)
                polynomials[label].add(poly)
                samples[label] += 1
    assert samples == {"E": 16, "Z": 16}
    for label in ("E", "Z"):
        ((_, inchi),) = ids[label]
        assert Chem.InchiToInchiKey(inchi) == KEYS[label]
        assert len(invariants[label]) == len(polynomials[label]) == 7
        print(f"{label}: seven isotope-directed Jones polynomials share {KEYS[label]}.")
    assert ids["E"].isdisjoint(ids["Z"])
    assert len(polynomials["E"] | polynomials["Z"]) == 9
    return {label: (ids[label], invariants[label], polynomials[label]) for label in ("E", "Z")}


if __name__ == "__main__":
    parents = ("free-32", "hopf-min-32", "solomon-32")
    first = check_positive_collisions((*parents, "whitehead-min-32"))
    alternate = check_positive_collisions((*parents, "whitehead-second-32"))
    assert first == alternate
    print("Both Whitehead minima reproduce fourteen (E/Z, Jones) classes across four positive-Hessian parents.")
