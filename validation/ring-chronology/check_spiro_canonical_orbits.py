"""Compare spiro SMILES with exhaustive signed molecular graph automorphisms.

RDKit supplies constitutional atom maps (without chirality) and the literal
neighbor order of tetrahedral tags. No canonical SMILES, CIP assignments, cell
frames or incidence-matrix reduction are used as an orbit oracle. For this
saturated C/halogen family, implicit H multiplicities are fixed by valence.
Permutations of methylene hydrogens act trivially at the tetrahedral poles.
Run with the repository's RDKit Python environment.
"""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

import numpy as np
from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'tools'))
import spiro_chain_parity as writer


UNSET = Chem.ChiralType.CHI_UNSPECIFIED
TAGS = (Chem.ChiralType.CHI_TETRAHEDRAL_CCW, Chem.ChiralType.CHI_TETRAHEDRAL_CW)


def molecule(cells, ends):
    """Construct the challenge without the writer, with poles numbered first."""
    mol = Chem.RWMol()
    n = len(cells) + bool(ends)
    for _ in range(n):
        mol.AddAtom(Chem.Atom('C'))
    for i, paths in enumerate(cells):
        for length in paths:
            current = i
            for _ in range(length):
                following = mol.AddAtom(Chem.Atom('C'))
                mol.AddBond(current, following, Chem.BondType.SINGLE)
                current = following
            mol.AddBond(current, (i + 1) % n, Chem.BondType.SINGLE)
    for i, element in zip((0, n - 1), ends):
        mol.AddBond(i, mol.AddAtom(Chem.Atom(element)), Chem.BondType.SINGLE)
        # The bracket H of [C@H] is an atom H-count, not a separate graph
        # vertex. RDKit uses this count when a SMILES traversal starts here.
        pole = mol.GetAtomWithIdx(i)
        pole.SetNumExplicitHs(1)
        pole.SetNoImplicit(True)
    Chem.SanitizeMol(mol)
    return mol.GetMol(), n


def literal(text):
    mol = Chem.MolFromSmiles(text, sanitize=False)
    assert mol is not None, text
    Chem.SanitizeMol(mol)
    return mol


def neighbors(mol):
    return tuple(tuple(b.GetIdx() for b in a.GetNeighbors()) for a in mol.GetAtoms())


def transport(source_neighbors, target_neighbors, mapping, n):
    """Changes of local tag convention under a whole-graph isomorphism.

    An implicit H occupies the last slot in both RDKit neighbor lists. Its
    position is fixed, so only the three explicit neighbors need comparing.
    """
    signs = []
    for i in range(n):
        order = target_neighbors[mapping[i]]
        positions = [order.index(mapping[j]) for j in source_neighbors[i]]
        signs.append(sum(a > b for a, b in combinations(positions, 2)) % 2)
    return signs


class Oracle:
    def __init__(self, mol, n):
        self.mol, self.n = mol, n
        self.neighbors = neighbors(mol)
        # Explicitly detect truncation (RDKit normally stops at 1000). The
        # largest control here has 9,216 constitutional atom maps.
        limit = 100_000
        maps = mol.GetSubstructMatches(mol, uniquify=False, useChirality=False,
                                       maxMatches=limit + 1)
        assert 0 < len(maps) <= limit, 'molecular automorphism search was truncated'
        actions = set()
        for mapping in maps:
            flips = transport(self.neighbors, self.neighbors, mapping, n)
            dest = mapping[:n]
            assert sorted(dest) == list(range(n))
            flip_mask = sum(v << j for v, j in zip(flips, dest))
            actions.add((dest, flip_mask))
        self.automorphisms = len(maps)
        # Traces that fix every pole can freely relabel indistinguishable
        # internal atoms. Retain this subgroup separately for partial inputs.
        self.fixed_masks = [mask for dest, mask in actions if dest == tuple(range(n))]
        self.reorientations = dict(actions)
        self.classes = {}
        for bits in range(1 << n):
            if bits in self.classes:
                continue
            for dest, flip_mask in actions:
                moved = sum(((bits >> i) & 1) << j for i, j in enumerate(dest)) ^ flip_mask
                assert self.classes.setdefault(moved, bits) == bits
        assert len(self.classes) == 1 << n

    def signature(self, word):
        """Return both the positioned constraints and their unlabelled union.

        Expand all unspecified hands. For the first result a SINGLE pole map
        must transport the whole set; within a fixed pole map the residual
        internal-atom permutations are equivalent representations of each hand.
        For the second result each completion has its own arbitrary pole map.
        """
        mask = sum(1 << i for i, b in enumerate(word) if b is not None)
        fixed = sum(1 << i for i, b in enumerate(word) if b == 1)
        if mask == (1 << self.n) - 1:
            singleton = frozenset((self.classes[fixed],))
            return singleton, singleton
        words = [bits for bits in self.classes if bits & mask == fixed]
        union = frozenset(self.classes[b] for b in words)
        rows = []
        for dest, flip in self.reorientations.items():
            image = set()
            for bits in words:
                moved = sum(((bits >> i) & 1) << j for i, j in enumerate(dest)) ^ flip
                image.add(min(moved ^ k for k in self.fixed_masks))
            rows.append(tuple(sorted(image)))
        return frozenset(min(rows)), union

    def read_output(self, text):
        """Pull a candidate's actual tags back to our template bond orders."""
        out = literal(text)
        assert (out.GetNumAtoms(), out.GetNumBonds()) == (self.mol.GetNumAtoms(), self.mol.GetNumBonds()), text
        mapping = out.GetSubstructMatch(self.mol, useChirality=False)
        assert mapping, ('wrong output constitution', text)
        flips = transport(self.neighbors, neighbors(out), mapping, self.n)
        word = []
        for i, flip in enumerate(flips):
            tag = out.GetAtomWithIdx(mapping[i]).GetChiralTag()
            word.append(None if tag == UNSET else TAGS.index(tag) ^ flip)
        return self.signature(word)


def encoded(mol):
    layout = writer.frames(mol)
    return writer.canonical_smiles(layout, writer.tag_key(mol, layout))


def expect_invalid(read, mol):
    try:
        read(mol)
    except ValueError:
        return
    raise AssertionError(f'{read.__name__} accepted an unsupported input')


def check_stereo_groups():
    source = 'F[C@H]1[C@@H](Cl)C1'
    absolute = literal(source + ' |a:1,2|')
    assert absolute.GetStereoGroups()[0].GetGroupType() == Chem.StereoGroupType.STEREO_ABSOLUTE
    assert encoded(absolute) == encoded(literal(source))
    for marker, group_type in (('o1', Chem.StereoGroupType.STEREO_OR),
                               ('&1', Chem.StereoGroupType.STEREO_AND)):
        mol = literal(source + f' |{marker}:1,2|')
        assert mol.GetStereoGroups()[0].GetGroupType() == group_type
        expect_invalid(writer.tag_key, mol)


def check_case(name, cells, ends, partial, stats, distinct_strings):
    mol, n = molecule(cells, ends)
    oracle = Oracle(mol, n)
    source_layout = writer.frames(mol)
    full_keys = {}
    for representative in set(oracle.classes.values()):
        for i in range(n):
            mol.GetAtomWithIdx(i).SetChiralTag(TAGS[(representative >> i) & 1])
        key = writer.tag_key(mol, source_layout)
        assert key not in full_keys, ('distinct complete classes share a key', name, key)
        full_keys[key] = representative
    params = Chem.SmilesWriteParams()
    params.canonical = False
    params.cleanStereo = False
    order = list(range(mol.GetNumAtoms()))
    Random(1957).shuffle(order)
    outputs, by_constraint = {}, {}
    for word in product((0, 1, None) if partial else (0, 1), repeat=n):
        for i, b in enumerate(word):
            mol.GetAtomWithIdx(i).SetChiralTag(UNSET if b is None else TAGS[b])
        expected = oracle.signature(word)
        key = writer.tag_key(mol, source_layout)
        actual_completions = frozenset(full_keys[k] for k in writer.completion_keys(key))
        assert actual_completions == expected[1], ('wrong completion set', name, word)
        out = writer.canonical_smiles(source_layout, key)
        if out not in outputs:
            outputs[out] = oracle.read_output(out)
            assert encoded(literal(out)) == out, ('rewrite changed', name, word, out)
        assert outputs[out] == expected, ('wrong output orbit(s)', name, word, out, expected, outputs[out])
        previous = by_constraint.setdefault(expected[0], out)
        assert previous == out, ('orbit split', name, word, previous, out)
        # Re-root and renumber through actual noncanonical SMILES (including
        # ring-closure or branch tags), independently of the writer under test.
        alt = Chem.MolToSmiles(Chem.RenumberAtoms(mol, order), params)
        assert oracle.read_output(alt) == expected, ('changed input spelling', name, word, alt)
        assert encoded(literal(alt)) == out, ('renumbering changed output', name, word, alt, out)
        stats['renumbered'] += 1
        stats['partial' if None in word else 'full'] += 1
    full_orbits = len(set(oracle.classes.values()))
    if not ends and len(set(cells)) == 1 and all(a == b for a, b in cells):
        assert full_orbits == 2 and oracle.automorphisms == 2 * n * (1 << n)
    if cells == ((1, 2),) * 5 and not ends:
        near = oracle.signature((1, None, None, None, 0))
        far = oracle.signature((1, None, None, 0, None))
        assert near[0] != far[0] and near[1] == far[1] and len(near[1]) == 6
        assert by_constraint[near[0]] != by_constraint[far[0]]
        assert len(outputs) == 39 and len({union for _, union in outputs.values()}) == 38
    assert distinct_strings.isdisjoint(outputs), ('different constitutions collide', name)
    distinct_strings.update(outputs)
    stats['constitutions'] += 1
    stats['full_orbits'] += full_orbits
    stats['outputs'] += len(outputs)
    stats['distinct completion sets'] += len({union for _, union in outputs.values()})
    print(f'{name}: {oracle.automorphisms} graph maps, {full_orbits} full orbits, {len(outputs)} outputs', flush=True)


def panel():
    equal, longer_equal = (1, 1), (2, 2)
    unequal, direct = (1, 2), (0, 1)
    for n in range(3, 10):
        yield f'equal cycle {n}', (equal,) * n, (), False
    # Every equal/unequal pattern of up to three cells with distinct ends,
    # including the same-size but constitutionally different six-member cells.
    for k in range(1, 4):
        for j, cells in enumerate(product((longer_equal, (1, 3)), repeat=k)):
            yield f'F/Cl {k}.{j}', cells, ('F', 'Cl'), True
    for j, cells in enumerate(((direct,), (unequal,), (equal, unequal),
                               (unequal, equal, unequal), (equal, unequal, equal),
                               (direct, equal, longer_equal, unequal))):
        yield f'F/F {j}', cells, ('F', 'F'), True
    for j, cells in enumerate(((equal, equal, unequal), (equal, unequal, unequal), (unequal,) * 3,
                               (direct, equal, direct, equal), (unequal, unequal, equal, equal),
                               (direct, longer_equal, unequal, equal), (unequal,) * 4,
                               (equal, unequal, equal, direct, unequal), (unequal,) * 5)):
        yield f'mixed cycle {j}', cells, (), True


def check_thin_tetrahedron(mol, layout):
    # Swapping the first and third pole indices reorders the two ligand
    # blocks at pole 1. The fourth port moves from the origin to (1,0,0).
    order = [2, 1, 0, *range(3, mol.GetNumAtoms())]
    conf = mol.GetConformer()
    for height in (1e-3, 1e-8):
        vertices = np.array(((0., 0., height), (1., 0., 0.),
                             (0., 1., 0.), (0., 0., 0.)))
        for atom, point in zip(layout.poles[1], vertices):
            conf.SetAtomPosition(atom, point)
        conf.SetAtomPosition(1, vertices.mean(axis=0))
        renumbered = Chem.RenumberAtoms(mol, order)
        if height == 1e-3:
            assert writer.coordinate_key(mol) == writer.coordinate_key(renumbered)
        else:
            expect_invalid(writer.coordinate_key, mol)
            expect_invalid(writer.coordinate_key, renumbered)


def check_coordinate_orders():
    """Artificial local geometry controls; these are not physical conformers."""
    vertices = np.array(((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)))
    count = 0
    for ends in ((), ('Cl', 'Cl'), ('Cl', 'F')):
        # With at least two internal carbons per arm, adjacent poles never
        # share a ligand; we can independently reflect each local tetrahedron.
        mol, n = molecule(((2, 2), (2, 3), (3, 4)), ends)
        mol = Chem.AddHs(mol)
        layout = writer.frames(mol)
        for signs in product((1, -1), repeat=n):
            conf = Chem.Conformer(mol.GetNumAtoms())
            for i, sign in enumerate(signs):
                center = np.array((10.0 * i, 0.0, 0.0))
                conf.SetAtomPosition(i, center)
                for atom, offset in zip(mol.GetAtomWithIdx(i).GetNeighbors(), vertices):
                    conf.SetAtomPosition(atom.GetIdx(), center + sign * offset)
            mol.RemoveAllConformers()
            mol.AddConformer(conf)
            Chem.AssignAtomChiralTagsFromStructure(mol, replaceExistingTags=True)
            assert writer.coordinate_key(mol, layout) == writer.tag_key(mol, layout), (ends, signs)
            count += 1
        if ends == ('Cl', 'F'):
            check_thin_tetrahedron(Chem.Mol(mol), layout)
        # The pole itself does not occur in its own ligand determinant. A
        # nonfinite center must still fail even with four finite ligand points.
        for invalid in (float('nan'), float('inf')):
            mol.GetConformer().SetAtomPosition(0, (invalid, 0.0, 0.0))
            expect_invalid(writer.coordinate_key, mol)
            expect_invalid(writer.coordinate_parity, mol)
    return count


def main():
    print(f'RDKit {rdBase.rdkitVersion}', flush=True)
    stats, distinct_strings = Counter(), set()
    for name, cells, ends, partial in panel():
        check_case(name, cells, ends, partial, stats, distinct_strings)
    check_stereo_groups()
    stats['local geometry controls'] = check_coordinate_orders()
    print(', '.join(f'{n} {k}' for k, n in sorted(stats.items())))


if __name__ == '__main__':
    main()
