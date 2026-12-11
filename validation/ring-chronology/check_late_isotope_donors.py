"""Transfer paired isotope marks between two fully configured cyclopentyl arms.

The focus is a CH bearing methyl and two 2-ethyl-5-methylcyclopentyl groups.
The six substituted ring CH sites and the focus have fixed tetrahedral frames.
Enumerate all six ring-frame bits and every symmetric marking of the three
CH positions per ring. Independently rank retained donors' carriers, predict
the focus from their ordered hands, and compare every paired full assignment.
Six further models replace ethyl by isopropyl and test donors activated by an
isotope mark on one methyl. The unmarked control is present in both encodings.
"""
import argparse
from collections import Counter, deque
from hashlib import sha256
from itertools import combinations, product
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase
from rdkit.Chem import rdDepictor

from check_hanson_duplicate_history import JAR_SHA256, read_labels
from check_late_isotope_transfer import check_stock_comparisons
from check_isotope_marker_transfer import isotope_pair
from check_mirror_cage_priority import full_word
from pendant_isotope_priority import PendantPriority


FOCUS = 1
LEFT = (2, 3, 7)
RIGHT = (10, 11, 15)
TAGS = (Chem.ChiralType.CHI_TETRAHEDRAL_CCW, Chem.ChiralType.CHI_TETRAHEDRAL_CW)


def ccw_hand(mol, atom, priorities):
    """Hand of a counterclockwise input frame under a strict priority order."""
    slots = [a.GetIdx() for a in mol.GetAtomWithIdx(atom).GetNeighbors()]
    permutation = [slots.index(p) for p in priorities]
    assert sorted(permutation) == [0, 1, 2, 3]
    return 'R' if sum(i > j for i, j in combinations(permutation, 2)) % 2 else 'S'


def donor_occurrences(mol, entry):
    """Read all real donors in complete constitutional breadth-first order."""
    tree = PendantPriority(mol, FOCUS, zero_duplicate_mass=True)
    pending = deque([(FOCUS, entry)])
    donors = []
    while pending:
        path = pending.popleft()
        node = tree.occurrence(path)
        previous = tree.occurrence(path[:-1])
        site = path[-1]
        # Rerooting the original tree leaves forward child subtrees intact.
        keys = {port: key[0] for port, key in tree.carrier_keys(path).items()}
        if site in LEFT + RIGHT:
            assert len(keys) == len(set(keys.values())) == 4, path
            ranked = sorted(keys, key=keys.__getitem__, reverse=True)
            donors.append((site, ccw_hand(mol, site, ranked)))
        forward = [v for v in tree.tree[node] if v != previous and tree.real[v]]
        assert len({keys[tree.physical[v]] for v in forward}) == len(forward), path
        forward.sort(key=lambda v: keys[tree.physical[v]], reverse=True)
        pending.extend(path + (tree.physical[v],) for v in forward)
    return donors


def predict(mol, occurrences, bits):
    flip = dict(zip(LEFT + RIGHT, bits, strict=True))
    opposite = {'R': 'S', 'S': 'R'}
    left, right = [tuple(opposite[hand] if flip[site] else hand for site, hand in arm)
                   for arm in occurrences]
    assert len(left) == len(right) == 5
    pairs_l = tuple(hand == left[0] for hand in left)
    pairs_r = tuple(hand == right[0] for hand in right)
    if pairs_l != pairs_r:
        rule, left_wins = '4b', pairs_l > pairs_r
    elif left[0] != right[0]:
        rule, left_wins = '5', left[0] == 'R'
    else:
        assert left == right
        return 'tie', '-'
    arms = (LEFT[0], RIGHT[0]) if left_wins else (RIGHT[0], LEFT[0])
    hydrogen, = (a.GetIdx() for a in mol.GetAtomWithIdx(FOCUS).GetNeighbors()
                 if a.GetAtomicNum() == 1)
    hand = ccw_hand(mol, FOCUS, (*arms, 0, hydrogen))
    return rule, hand.lower() if rule == '5' else hand


def check_stock_prefixes(sdf, jar, queries, predictions):
    """Inspect the actual direct comparisons; query indices start at zero."""
    expected = [[(sites, hand, values) for sites, (hand, values) in zip(queries, row, strict=True)]
                for row in predictions]
    check_stock_comparisons(sdf, jar, expected)


def prefix(rule, sign):
    return {'2': [0, 0, sign], '4b': [0] * 5 + [sign], '5': [0] * 7 + [2 * sign],
            'tie': [0] * 9}[rule]


def active_controls(sdf, jar):
    base = Chem.AddHs(Chem.MolFromSmiles('CC(C1C(C)CCC1C(C)C)C1C(C)CCC1C(C)C'))
    for site in (1, 2, 3, 7, 8, 11, 12, 16, 17):
        base.GetAtomWithIdx(site).SetChiralTag(TAGS[int(site == 17)])
    rdDepictor.Compute2DCoords(base)
    # Corresponding ring frames agree. Only the isopropyl frames are opposite.
    # With unmarked methyls both donors are nonstereogenic. Exchanging the
    # two marked methyls reverses the donor hands and the like-pair winner.
    cases = [((), '--SR---R---SR---R---', 0),
             ((9, 18), '-SSR---RS--SR---RR--', 1),
             ((10, 19), '-RSR---RR--SR---RS--', -1)]
    queries = [(FOCUS, 2, 11), (8, 9, 10), (17, 18, 19)]
    labels, expected = {}, []
    with Chem.SDWriter(str(sdf)) as writer:
        for marks, predicted, sign in cases:
            for isotope, mol in zip(('13C', 'D'), isotope_pair(base, dict.fromkeys(marks, 13)),
                                    strict=True):
                word = full_word(mol, 20)
                assert word == predicted, (marks, isotope, word)
                name = f'active-methyl-{sign}-{isotope}'
                mol.SetProp('_Name', name)
                mol.SetProp('PREDICTED_FOCUS_RULE', '4b' if sign else 'tie')
                mol.SetProp('FOCUS_ONE_BASED', str(FOCUS + 1))
                writer.write(mol)
                labels[name] = ' '.join(f'{i}{c}' for i, c in enumerate(word, 1) if c != '-')
                rules = ('4b', '2', '2') if sign else ('tie', 'tie', 'tie')
                expected.append([(word[site], prefix(rule, sign))
                                 for (site, _, _), rule in zip(queries, rules, strict=True)])
    if jar is not None:
        assert read_labels(str(jar), sdf, len(labels)) == labels
        check_stock_prefixes(sdf, jar, queries, expected)


def check(sdf, jar):
    mol = Chem.AddHs(Chem.MolFromSmiles('CC(C1C(C)CCC1CC)C1C(C)CCC1CC'))
    rdDepictor.Compute2DCoords(mol)
    arms = [donor_occurrences(mol, entry) for entry in (LEFT[0], RIGHT[0])]
    assert [site + 8 for site, _ in arms[0]] == [site for site, _ in arms[1]]
    count, labels = Counter(), {}
    predictions = []
    with Chem.SDWriter(str(sdf)) as writer:
        for bits in product((0, 1), repeat=6):
            base = Chem.Mol(mol)
            for site, bit in zip((FOCUS, *LEFT, *RIGHT), (0, *bits), strict=True):
                base.GetAtomWithIdx(site).SetChiralTag(TAGS[bit])
            rule, predicted = predict(base, arms, bits)
            for mask in range(8):
                marks = {v: 13 for i, pair in enumerate(zip(LEFT, RIGHT, strict=True))
                         if mask & (1 << i) for v in pair}
                words = []
                for isotope, model in zip(('13C', 'D'), isotope_pair(base, marks), strict=True):
                    word = full_word(model, 18)
                    assert word[FOCUS] == predicted, (bits, mask, isotope, word, predicted)
                    name = ''.join(map(str, bits)) + f'-{mask}-{isotope}'
                    model.SetProp('_Name', name)
                    model.SetProp('PREDICTED_FOCUS_RULE', rule)
                    model.SetProp('FOCUS_ONE_BASED', str(FOCUS + 1))
                    writer.write(model)
                    labels[name] = ' '.join(f'{i}{c}' for i, c in enumerate(word, 1) if c != '-')
                    words.append(word)
                    # In this CCW focus frame, left priority gives S, right gives R.
                    sign = 1 if predicted.upper() == 'S' else -1
                    predictions.append([(predicted, prefix(rule, sign))])
                assert words[0] == words[1], (bits, mask, words)
                count[rule] += 1
    assert count == {'4b': 384, '5': 64, 'tie': 64} and len(labels) == 1024
    if jar is not None:
        if sha256(jar.read_bytes()).hexdigest() != JAR_SHA256:
            raise ValueError('Expected the pinned Centres 1.0 release jar')
        assert read_labels(str(jar), sdf, len(labels)) == labels
        check_stock_prefixes(sdf, jar, [(FOCUS, LEFT[0], RIGHT[0])], predictions)
    return count


def main():
    if not __debug__ or rdBase.rdkitVersion != '2025.09.6':
        raise SystemExit('Use RDKit 2025.09.6 with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--centres-jar', type=Path, default=os.environ.get('CENTRES_JAR'))
    parser.add_argument('--structures', type=Path, help='save the 1,024 explicit-H SDF models')
    parser.add_argument('--controls-structures', type=Path, help='save the six isotope-active controls')
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        count = check(args.structures or Path(temp) / 'donors.sdf', args.centres_jar)
        active_controls(args.controls_structures or Path(temp) / 'active.sdf', args.centres_jar)
    engine = 'RDKit and stock Centres' if args.centres_jar else 'RDKit'
    stage = 'stock-confirmed' if args.centres_jar else 'predicted'
    print(f'Predicted focus matches {engine} on 1,024 models. '
          f"Transfer pairs by {stage} stage: {count['4b']} Rule 4b, "
          f"{count['5']} Rule 5, {count['tie']} ties.")
    print('Six isopropyl controls: unmarked focus unassigned; corresponding methyl marks '
          'give S or R in both isotope encodings.')


if __name__ == '__main__':
    main()
