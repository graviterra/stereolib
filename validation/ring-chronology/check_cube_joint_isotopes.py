"""Replay simultaneous cubane C/H assignments against fresh and redirected trees and RDKit."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
import os
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase

from check_cage_isotope_activation import cage, prism
from check_hanson_duplicate_history import JAR_SHA256, read_labels
from check_mirror_cage_priority import full_word
from alkene_occurrence_priority import retained_tree
from alkene_rule1a_reporter import ReporterLimit
from cube_joint_isotopes import cube_joint_descriptors
from fresh_isotope_priority import true_weight
from isotope_priority_key import carrier_keys, first_difference, priority_keys


# The axes through carbon 0 in its backward, forward, rung frame.
NEAR = (3, 1, 4)
FAR = (5, 7, 2)
CARBONS = (12, 0, 13, 14)
HYDROGENS = (1, 0, 2, 3)


def mass_words(axes, rng):
    carbon = [rng.choice(CARBONS) for _ in range(8)]
    hydrogen = [rng.choice(HYDROGENS) for _ in range(8)]
    for near, far, (nc, fc, nh, fh) in zip(NEAR, FAR, axes):
        carbon[near], carbon[far] = nc, fc
        hydrogen[near], hydrogen[far] = nh, fh
    return carbon[:4], carbon[4:], hydrogen[:4], hydrogen[4:]


def compare_entries(mol, repeated, single, descriptor):
    atoms = list(mol.GetAtoms())
    z = [a.GetAtomicNum() for a in atoms]
    adj = [[n.GetIdx() for n in a.GetNeighbors()] for a in atoms]
    mass = [true_weight(a.GetAtomicNum(), a.GetIsotope()) for a in atoms]
    physical, tree, _, origin, weight, _, _ = retained_tree(
        0, z, adj, {}, mass, {}, 3000, ReporterLimit)
    hands = []
    for axis in repeated:
        entry, = (child for child in tree[0] if physical[child] == NEAR[axis])
        next_ports = tree[entry]
        keys = priority_keys(
            [(entry, p) for p in next_ports],
            lambda edge: [(edge[1], c) for c in tree[edge[1]] if c != edge[0]],
            lambda edge: (z[physical[edge[1]]], origin[edge[1]], weight[edge[1]]))
        assert len(set(keys)) == 4
        ordered = [physical[p] for _, p in sorted(zip(keys, next_ports), reverse=True)]
        other, = (a for a in repeated if a != axis)
        a_plus_b, a_plus_c = FAR[single], FAR[other]
        directions = (a_plus_c, a_plus_b) if descriptor == 'r' else (a_plus_b, a_plus_c)
        assert ordered == [0, *directions, NEAR[axis] + 8], (descriptor, ordered, directions)
        positions = [adj[NEAR[axis]].index(p) for p in ordered]
        odd = sum(a > b for i, a in enumerate(positions) for b in positions[i+1:]) % 2
        clockwise = atoms[NEAR[axis]].GetChiralTag() == Chem.ChiralType.CHI_TETRAHEDRAL_CW
        hands.append('R' if clockwise != bool(odd) else 'S')
    assert set(hands) == {'R', 'S'}


def local_panel():
    # Every sign pattern for the four coordinates under test, including
    # disagreement between successive positions and the complete tie.
    rng = Random(607441)
    for signs in product((-1, 0, 1), repeat=4):
        pairs = []
        for sign, alphabet in zip(signs, (CARBONS, CARBONS, HYDROGENS, HYDROGENS)):
            if sign:
                low, high = sorted(rng.sample(range(4), 2))
                low, high = alphabet[low], alphabet[high]
                pairs.append((high, low) if sign == 1 else (low, high))
            else:
                m = rng.choice(alphabet)
                pairs.append((m, m))
        left, right = zip(*pairs)
        third = tuple(rng.choice(a) for a in (CARBONS, CARBONS, HYDROGENS, HYDROGENS))
        for last in (third, left):
            axes = (left, right, last)
            yield mass_words(axes, rng), axes, signs


def run(jar):
    _, base = cage(*prism(4))
    expected = {}
    entries = 0
    with TemporaryDirectory() as work:
        path = Path(work) / 'cube.sdf'
        with Chem.SDWriter(str(path)) as writer:
            for i, (layers, axes, signs) in enumerate(local_panel()):
                mol = Chem.Mol(base)
                for atom, mass in zip(mol.GetAtoms(), sum(layers, [])):
                    atom.SetIsotope(mass)
                name = f'cube-joint-{i}'
                mol.SetProp('_Name', name)
                word = ''.join(cube_joint_descriptors(*layers))
                observed = full_word(mol, 8)
                assert word == observed, (name, layers, word, observed)
                expected[name] = ' '.join(f'{j+1}{d}' for j, d in enumerate(word) if d != '-')
                writer.write(mol)
                keys = carrier_keys(mol, 0, NEAR, policy='zero')
                order = next((s for s in (signs[0], -signs[1], signs[2], -signs[3]) if s), 0)
                assert first_difference(keys[0], keys[1]) == (order, 2 if order else None)
                groups = {axis: [j for j, a in enumerate(axes) if a == axis] for axis in axes}
                if len(groups) == 2:
                    repeat, = (g for g in groups.values() if len(g) == 2)
                    single, = (g[0] for g in groups.values() if len(g) == 1)
                    compare_entries(mol, repeat, single, word[0])
                    entries += 2
                elif len(groups) == 1:
                    assert word[0] == '-'
        if jar:
            if sha256(jar.read_bytes()).hexdigest() != JAR_SHA256:
                raise ValueError('Expected the pinned Centres 1.0 release jar')
            observed = read_labels(str(jar), path, len(expected))
            for name, labels in expected.items():
                assert labels == observed[name], (name, labels, observed[name])
    print(f'{len(expected)} cubanes, {8 * len(expected)} RDKit descriptors, '
          f'{len(expected)} fresh axis pairs and {entries} redirected entry orders.'
          + (' All match pinned Centres 1.0.' if jar else ''))


if __name__ == '__main__':
    if not __debug__ or rdBase.rdkitVersion != '2025.09.6':
        raise SystemExit('Run with assertions and RDKit 2025.09.6')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--centres-jar', type=Path, default=os.environ.get('CENTRES_JAR'))
    run(parser.parse_args().centres_jar)
