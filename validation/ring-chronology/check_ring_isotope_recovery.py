"""Independent isotope-aware RDKit checks and sharp pointed CHCl counts."""

from collections import Counter
from itertools import product

from rdkit import Chem, rdBase

from check_halocycloalkane_priority import letters, molecule
from check_branched_cycloalkane_stereo import build_graph, CF3, ET, ME
from heterocycle_ring_recovery import read_ring_frame
from ring_isotope_recovery import from_marked_graph, recover_branched, recover_chcl, tagged_branched, tagged_chcl



def isotope_copy(mol, mark):
    m = Chem.Mol(mol)
    for atom in m.GetAtoms():
        if atom.GetAtomicNum() == 6:
            atom.SetIsotope(13 if atom.GetIdx() == mark else 12)
    return m


def graph_labels(m, sites):
    return "".join(x or "." for x in letters(m, sites))


def mirror_listing(h, j):
    # This is reversal of numbering with the physical isotope position held fixed.
    return "".join("0" if h[(2*j-i) % len(h)] == "1" else "1" for i in range(len(h)))


def uniform():
    count = 0
    for n in range(3, 11):
        frequencies = Counter()
        for d in product("01", repeat=n):
            h = "".join(d)
            mol = molecule([17]*n, [v == "1" for v in h])
            for j in (0, n-1):
                answer = graph_labels(isotope_copy(mol, j), range(n))
                assert answer == tagged_chcl(h, j)
                candidates = recover_chcl(answer, j)
                assert h in candidates and set(candidates) <= {h, mirror_listing(h, j)}
                if j == 0:
                    frequencies[answer] += 1
                count += 1
        poles = 1 if n % 2 else 2
        duplicates = 2**((n + poles)//2 - 1)
        assert Counter(frequencies.values()) == {2: duplicates, 1: 2**n - 2*duplicates}
    print(f"RDKit {rdBase.rdkitVersion}: {count} isotope-marked uniform graphs; C3-C10 spectrum agrees.")


def general():
    # Include no donors, two isolated antipodal donors, unequal sides supplied in
    # opposite orders at reflection-related sites, and complex higher-ranked ligands.
    trials = 0
    for pairs in ([((1, 1))]*6, [(17, 1),(1, 1),(1, 1),(1, 9),(1, 1),(1, 1)],
                  [(1, CF3),(17, ME),(ME, 17),(CF3, 1),(ME, 17),(17, ME)],
                  [(ET, CF3),(ME, 1),(1, 1),(1, ME)]):
        for h in product(*[(None,) if a == b else (False, True) for a,b in pairs]):
            m = build_graph(pairs,h)
            for j in {0, len(pairs)//2}:
                labs = letters(isotope_copy(m,j),range(len(pairs)))
                actual = [x.descriptor for x in tagged_branched(pairs,h,j)]
                assert actual == labs,(pairs,h,j,actual,labs)
                candidates = recover_branched(pairs, labs, j)
                assert "".join("." if v is None else str(int(v)) for v in h) in candidates
                assert len(candidates) <= 2
                trials += 1
    for smi in ("O1[C@H](F)[C@H](O)[C@H](F)1","S1[C@H](F)[C@H](O)[C@H](F)1",
                "C([C@@H]1[C@H]([C@@H]([C@H]([C@H](O1)O)O)O)O)O"):
        m = Chem.MolFromSmiles(smi)
        ring, sites, h = read_ring_frame(m)
        for j, v in enumerate(ring):
            if m.GetAtomWithIdx(v).GetAtomicNum() != 6:
                continue
            g = isotope_copy(m, v)
            labs = letters(g, ring)
            assert from_marked_graph(g) == dict(zip(ring, labs, strict=True))
            natural = Chem.Mol(g)
            for atom in natural.GetAtoms():
                if atom.GetIsotope() == 12:
                    atom.SetIsotope(0)
            assert from_marked_graph(natural) == dict(zip(ring, letters(natural,ring), strict=True))
            assert labs == [r.descriptor for r in tagged_branched(sites,h,j)]
            assert "".join("." if k is None else str(int(k)) for k in h) in recover_branched(sites,labs,j)
            trials += 1
    mixed = molecule([17]*3,[False]*3)
    mixed.GetAtomWithIdx(0).SetIsotope(13)
    mixed.GetAtomWithIdx(1).SetIsotope(12)
    assert graph_labels(mixed,range(3)) == "SSR"
    try:
        from_marked_graph(mixed)
    except ValueError as e:
        assert "mix" in str(e)
    else:
        raise AssertionError("Mixed explicit and unspecified carbon masses passed")
    for smi in ("C1CC1", "[13CH2]1[13CH2]C1", "[13CH3]C1CC1", "[2H][13CH]1CC1"):
        try:
            from_marked_graph(Chem.MolFromSmiles(smi))
        except ValueError:
            continue
        raise AssertionError("Unsupported isotope labelling passed: " + smi)
    print(f"Branched carbon, O/S and carbohydrate isotope controls: {trials}.")


def original_fibre():
    from ring_cip_inverse_count import W, C, inverse

    inputs, _ = inverse(W+C)
    marked = set()
    two = 0
    for h in inputs:
        m = molecule([17]*len(h),[c == "1" for c in h])
        label = graph_labels(isotope_copy(m,0),range(len(h)))
        assert label == tagged_chcl(h)
        candidates = recover_chcl(label)
        assert h in candidates and set(candidates) <= {h, mirror_listing(h,0)}
        two += len(candidates) == 2
        marked.add(label)
    assert len(inputs) == len(marked) == 1287
    print(f"C48: 1,287 distinct marked words; all 61,776 RDKit sites agree. Two indexed presentations: {two}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    uniform()
    general()
    original_fibre()
