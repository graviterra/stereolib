"""Classify all partial observations of the C46 cage and compare exchange with completion-set semantics."""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import sys

from rdkit import Chem, rdBase

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from check_alkene_network_switching import LENGTHS, canonical, network
from ring_alkene_exchange import literal_molecule, read_parent, recover


def orbit(hands, frames):
    # The arm lengths distinguish the two sides and the three spokes. Only
    # permutations of the two hubs on each side remain in this indexed drawing.
    return min((tuple(hands[i] for i in (l, 1-l, 2+r, 3-r)),
                tuple(-1 if b < 0 else b ^ l ^ r for b in frames))
               for l, r in product(range(2), repeat=2))


def completions(hands, bits):
    return frozenset(orbit(w[:4], w[4:]) for w in product(*[
        (0, 1) if value < 0 else (value,) for value in hands + bits]))


def observation(base, arms, hands, bits):
    m = Chem.Mol(base)
    for i, h in enumerate(hands):
        if h >= 0:
            m.GetAtomWithIdx(i).SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CCW if h
                                             else Chem.ChiralType.CHI_TETRAHEDRAL_CW)
    for i, (bit, (left, right)) in enumerate(zip(bits, arms, strict=True)):
        if bit >= 0:
            bond = m.GetBondBetweenAtoms(4+2*i, 5+2*i)
            bond.SetStereoAtoms(left[0], right[0])
            bond.SetStereo(Chem.BondStereo.STEREOTRANS if bit else Chem.BondStereo.STEREOCIS)
    Chem.SetDoubleBondNeighborDirections(m)
    return m


def check(legacy):
    Chem.SetUseLegacyStereoPerception(legacy)
    base, arms = network(2, [(0, 1)]*3, LENGTHS)
    records = defaultdict(set)
    stock = defaultdict(set)
    representatives = defaultdict(set)
    for w in product((-1, 0, 1), repeat=7):
        h, b = w[:4], w[4:]
        o = orbit(h, b)
        m = observation(base, arms, h, b)
        records[o].add(Chem.MolToInchi(m))
        text = Chem.MolToSmiles(m)
        stock[text].add(o)
        if o == (h, b):
            representatives[text].add(o)
    assert len(records) == 621 and all(len(v) == 1 for v in records.values())
    assert len(set.union(*records.values())) == 621
    assert len(representatives) == (270 if legacy else 504), len(representatives)
    assert len(stock) == (270 if legacy else 1011), len(stock)
    comp = {o: completions(*o) for o in records}
    assert len(set(comp.values())) == 540
    by_inchi = {inchi: state for state, values in records.items() for inchi in values}
    same_set = enlarged = 0
    verified = set()
    imported_strings = defaultdict(set)
    stock_inchi_success = repaired_smiles_success = 0
    for (h, b), values in records.items():
        inchi, = values
        result = recover(inchi, partial=True)
        assert result.configuration == canonical(LENGTHS, h, b)
        assert Chem.MolToInchi(literal_molecule(result.smiles)) == inchi
        verified.add(result.smiles)
        imported = Chem.MolFromInchi(inchi)
        at_import = Chem.MolToInchi(imported)
        ordinary = Chem.MolToSmiles(imported)
        imported_strings[ordinary].add((h, b))
        returned = Chem.MolToInchi(Chem.MolFromSmiles(ordinary))
        assert returned == at_import
        if returned == inchi:
            stock_inchi_success += 1
        else:
            # Compare whole graph classes, without fixing arbitrary hub numbers.
            before, after = comp[h, b], comp[by_inchi[returned]]
            assert by_inchi[returned] == (h, (-1,) * 3)
            assert before <= after
            if before == after:
                assert b.count(-1) == 2
                same_set += 1
            else:
                if not legacy:
                    assert b[0] == -1 and b.count(-1) == 1
                    assert len(after) == 2 * len(before)
                enlarged += 1
        reread = Chem.MolToSmiles(Chem.MolFromSmiles(result.smiles))
        repaired_smiles_success += Chem.MolToInchi(Chem.MolFromSmiles(reread)) == inchi
    assert len(verified) == 621
    assert stock_inchi_success == len(imported_strings) == (270 if legacy else 504)
    assert (same_set, enlarged) == (81, 270 if legacy else 36)
    print(f"legacy={legacy}: {stock_inchi_success} unchanged identifiers, "
          f"{same_set} changed with equal completion sets, {enlarged} with larger sets")
    assert repaired_smiles_success == (270 if legacy else 621)
    if not legacy:
        disjoint = sum(any(comp[a].isdisjoint(comp[b]) for a, b in combinations(group, 2))
                       for group in stock.values())
        assert disjoint == 18
        h = (-1,)*4
        same, opposite = orbit(h, (-1, 0, 0)), orbit(h, (-1, 0, 1))
        assert len(comp[same]) == len(comp[opposite]) == 20 and comp[same].isdisjoint(comp[opposite])
        assert any({same, opposite} <= group for group in imported_strings.values())
        assert len(comp[same] | comp[opposite]) == 40
        table = ROOT / "docs/papers/data/alkene-theta/partial-exchange.tsv"
        for row, state in zip(table.read_text().splitlines()[1:], (same, opposite), strict=True):
            relation, inchi, text = row.split("\t")
            assert relation == ("same" if state == same else "opposite")
            assert inchi in records[state] and read_parent(text, partial=True) == canonical(LENGTHS, *state)
            assert Chem.MolToInchi(literal_molecule(text)) == inchi
    print(f"legacy={legacy}: {len(stock)} stock strings ({len(representatives)} on orbit representatives), {len(verified)} recovered partial observations, "
          f"{len(set(comp.values()))} distinct sets of complete configurations")


if __name__ == "__main__":
    initial = Chem.GetUseLegacyStereoPerception()
    try:
        # Undefined sites are deliberate in this enumeration.
        with rdBase.BlockLogs():
            for legacy in (True, False):
                check(legacy)
    finally:
        Chem.SetUseLegacyStereoPerception(initial)
