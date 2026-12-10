"""Compare canonical keys with direct pair readings and isolate the two sort passes."""
from itertools import permutations
from pathlib import Path
import sys

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))

from alkene_rule1a_reporter import ReporterLimit, from_smiles
from check_cyclic_isotope_priority import REFERENCE, RING_MIDDLE, molecule, reordered
from check_isotope_mass_reversals import specimen
from check_origin_source_examples import CASES
from fresh_isotope_priority import compare_carriers
from isotope_priority_key import carrier_keys, first_difference, priority_keys
from neutral_mancude import _localized


def check_abstract():
    # Each node is (tuple of stage labels, children). The two competing children
    # match at their roots under stage 0, but the internal child outranks the leaf.
    def tree(internal, leaf):
        tip = ((0, 0), ())
        return ((0, 0), (((0, internal), (tip,)), ((0, leaf), ())))

    def keys(*trees, reverse=False, **options):
        return priority_keys(trees, lambda n: n[1][::-1] if reverse else n[1],
                             lambda n: n[0], **options)

    a, b, c = keys(tree(0, 3), tree(2, 1), tree(3, 0))
    # A beats B in the shallow pass although B puts its heavier internal child
    # first in deep order. C beats A only when that second row is observed.
    assert a[1][1][0] == ((3, 0), (0, 3))
    assert b[1][1][0] == ((2, 1), (2, 1))
    assert c[1][1][0] == ((3, 0), (3, 0))
    assert first_difference(a, b) == (1, 1)
    assert first_difference(a, c) == (-1, 1)
    assert keys(tree(0, 3), tree(2, 1), tree(3, 0), reverse=True) == (a, b, c)

    def fifo(deeper, nearer):
        high = ((2,), (((0,), (((deeper,), ()),)),))
        low = ((1,), (((nearer,), ()),))
        return ((0,), (low, high))
    assert first_difference(*keys(fifo(9, 0), fifo(0, 1))) == (-1, 0)

    chain = ((0, 0, 0, 9), ())
    other = ((0, 0, 0, 8), ())
    for _ in range(8):
        chain = ((1, 1, 1, 1), (chain, chain))
        other = ((1, 1, 1, 1), (other, other))
    assert first_difference(*keys(chain, other)) == (1, 3)
    try:
        keys(chain, max_rows=100)
    except ReporterLimit:
        pass
    else:
        raise AssertionError("The repeated binary tree must exceed the row budget")


RULES = ("1a", "1b", "2")


def molecular_cases():
    for name, smiles, focus, ports, senior, _, _ in CASES:
        yield name, from_smiles(smiles), focus, ports, (1 if senior == ports[0] else -1, "1b")
    for size in RING_MIDDLE:
        mol, focus, ports, _ = molecule(size, REFERENCE)
        yield f"cyclic imine {size}", mol, focus, ports, None
    for element in ("O", "N"):
        for isotope in (0, 12, 13, 14):
            smiles, focus, ports, _ = specimen(element, isotope, "@")
            yield smiles, from_smiles(smiles), focus, ports, None
    # Each of the four-port examples checks all 12 directed comparisons,
    # including a tied pair, remote marked sites and fractional duplicate ranks.
    for smiles in (
        "C(C1CCOC1)(C1CCOC1)(N1CCCC1)F",
        "C(C1CC2(OCC2)C1)(C1CC2(O[13CH2]C2)C1)(C1CN1)Cl",
        "C(c1ccccn1)(c1cc[13cH]cn1)(c1ccncc1)Br",
        "C(C1CC2NCC1C2)(C1CC2N[13CH2]C1C2)(C#N)I",
        "C(C1CCC(=O)N1)(C1CC[13C](=O)N1)(C1CCCO1)F",
    ):
        mol = from_smiles(smiles)
        ports = tuple(n.GetIdx() for n in mol.GetAtomWithIdx(0).GetNeighbors())
        yield smiles, mol, 0, ports, None


def check_molecules():
    decisions, counts = set(), dict(effective=0, zero=0)
    for name, mol, focus, ports, expected in molecular_cases():
        # Fix the explicit Kekule table before permuting its records.
        mol = _localized(mol)
        for policy in counts:
            options = {"effective_mass": True} if policy == "effective" else {"zero_duplicate_mass": True}
            original_keys = None
            for trial in range(3):
                ordered, root, ligands = reordered(mol, focus, ports, trial)
                words = carrier_keys(ordered, root, ligands, policy=policy)
                if original_keys is None:
                    original_keys = words
                assert words == original_keys, (name, policy, trial)
                for i, j in permutations(range(len(ligands)), 2):
                    pair = ligands[i], ligands[j]
                    actual = compare_carriers(ordered, root, pair, **options)
                    sign, stage = first_difference(words[i], words[j])
                    want = sign, None if stage is None else RULES[stage]
                    assert (actual.sign, actual.rule) == want, (name, trial, pair, policy, actual, want)
                    if expected is not None and i == 0:
                        assert want == expected, (name, policy, want, expected)
                    decisions.add(actual.rule)
                    counts[policy] += 1
    assert decisions == {None, *RULES}
    return counts


def check_labelled_dodecahedrane():
    # Generalized Petersen G(10,2): outer decagon, ten spokes, two inner pentagons.
    cage = Chem.RWMol()
    for _ in range(20):
        cage.AddAtom(Chem.Atom(6))
    for i in range(10):
        for a, b in ((i, (i + 1) % 10), (i, 10 + i), (10 + i, 10 + (i + 2) % 10)):
            cage.AddBond(a, b, Chem.BondType.SINGLE)
    mol = cage.GetMol()
    mol.GetAtomWithIdx(0).SetIsotope(13)
    Chem.SanitizeMol(mol)
    mol = Chem.AddHs(mol)
    focus = 2
    hydrogen, = (a.GetIdx() for a in mol.GetAtomWithIdx(focus).GetNeighbors()
                 if a.GetAtomicNum() == 1)
    assert Chem.GetShortestPath(mol, focus, 0) == (2, 1, 0)
    # The label is reached immediately via 1, via 12,10,0 on a face and last
    # via 3. Each pair of cage ports ties through both constitutional stages.
    ports = (1, 12, 3, hydrogen)
    for policy in ("effective", "zero"):
        words = carrier_keys(mol, focus, ports, policy=policy)
        for i, j in permutations(range(4), 2):
            stage = 0 if 3 in (i, j) else 2
            assert first_difference(words[i], words[j]) == (1 if i < j else -1, stage)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_abstract()
    counts = check_molecules()
    check_labelled_dodecahedrane()
    print(f"Both row passes, FIFO, four stages and row limit checked. "
          f"Native molecular sign and deciding stage agreed on {counts}. "
          f"Monolabelled dodecahedrane gave 1 > 12 > 3 > H under both policies.")
