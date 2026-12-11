"""Check ordered carbon isotope masses against full molecular prism comparisons."""
from collections import Counter
from hashlib import sha256
from itertools import product
import os
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

from check_cage_isotope_activation import cage, prism
from check_hanson_duplicate_history import JAR_SHA256, read_labels
from check_mirror_cage_priority import full_word
from centres_isotope_order import compare_carriers as stock_carriers
from fresh_isotope_priority import compare_carriers
from isotope_priority_key import carrier_keys, first_difference
from prism_isotope_descriptors import prism_mass_descriptors


# Unspecified carbon has a greater standard atomic weight than explicit 12C.
MASSES = (12, 0, 13, 14)


def label_masses(base, layers):
    mol = Chem.Mol(base)
    for carrier in mol.GetAtoms():
        if carrier.HasProp("_CIPCode"):
            carrier.ClearProp("_CIPCode")
    for i, mass in enumerate((*layers[0], *layers[1])):
        mol.GetAtomWithIdx(i).SetIsotope(mass)
    return mol


def check_molecule(base, layers, layer=0, column=0):
    mol = label_masses(base, layers)
    atom = layer * len(layers[0]) + column
    rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=[atom], maxRecursiveIterations=25_000_000)
    center = mol.GetAtomWithIdx(atom)
    # A restricted target list can withhold the other stereocentres needed
    # as auxiliary donors. For unresolved targets run the complete assignment.
    observed = (center.GetProp("_CIPCode") if center.HasProp("_CIPCode")
                else full_word(mol, 2 * len(layers[0]))[atom])
    predicted = prism_mass_descriptors(*layers)[layer][column]
    assert observed == predicted, (layers, layer, column, observed, predicted)
    return mol, observed


def check_pentagon():
    _, base = cage(*prism(5))
    phases = Counter()
    for own_back, across_back, own_forward, across_forward in product(MASSES, repeat=4):
        # The first rail carbons are equal. At sphere two the pure rail and
        # the rung children lie in the same shallow row on each side.
        layers = ([0, 0, own_forward, own_back, 0], [0, across_forward, 0, 0, across_back])
        mol, observed = check_molecule(base, layers)
        order = compare_carriers(mol, 0, (4, 1), zero_duplicate_mass=True)
        expected_by_sign = {0: "s", 1: "R", -1: "S"}
        assert observed == expected_by_sign[order.sign], (layers, order, observed)
        phases[order.phase, order.sign] += 1

        if (own_back, across_back, own_forward, across_forward) == (0, 14, 13, 0):
            assert (observed, order.phase) == ("R", "shallow sort")
        if (own_back, across_back, own_forward, across_forward) == (0, 13, 13, 0):
            assert (observed, order.phase) == ("S", "recursive sort")
    # All unequal multisets resolve shallowly. Swaps of two unequal masses
    # require the recursive row; identical ordered pairs retain the mirror.
    assert phases == {
        ("shallow sort", 1): 114, ("shallow sort", -1): 114,
        ("recursive sort", 1): 6, ("recursive sort", -1): 6, (None, 0): 16,
    }, phases


def check_cube():
    _, base = cage(*prism(4))
    axes = (1, 3, 4)
    antipodes = (7, 5, 2)
    # Exhaust every assignment to the three neighbours and their antipodes.
    # The two remaining atoms, which are fixed by all focus-preserving
    # symmetries, also range over the full mass alphabet during the sweep.
    for index, values in enumerate(product(MASSES, repeat=6)):
        labels = [0] * 8
        labels[0] = MASSES[index % 4]
        labels[6] = MASSES[(index // 4) % 4]
        for i, mass in zip((*axes, *antipodes), values):
            labels[i] = mass
        mol, _ = check_molecule(base, (labels[:4], labels[4:]))
        keys = carrier_keys(mol, 0, axes, policy="zero")
        codes = [(MASSES.index(near), -MASSES.index(far)) for near, far in zip(values[:3], values[3:])]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            assert first_difference(keys[i], keys[j])[0] == (codes[i] > codes[j]) - (codes[i] < codes[j])


def check_cube_shells():
    """Cover all weak orders of the four distance-shell masses at a cubic corner."""
    _, base = cage(*prism(4))
    expected = {}
    with TemporaryDirectory() as work:
        path = Path(work) / "ordered-shells.sdf"
        with Chem.SDWriter(str(path)) as writer:
            for root, near, far, antipode in product(MASSES, repeat=4):
                layers = ([root, near, far, near], [near, far, antipode, far])
                mol = label_masses(base, layers)
                name = f"cube-{root}-{near}-{far}-{antipode}"
                mol.SetProp("_Name", name)
                letters = full_word(mol, 8)
                assert letters[0] == "-" and letters == "".join(prism_mass_descriptors(*layers)), (name, letters)
                expected[name] = " ".join(f"{i + 1}{letter}" for i, letter in enumerate(letters) if letter != "-")
                writer.write(mol)
        if jar := os.environ.get("CENTRES_JAR"):
            if sha256(Path(jar).read_bytes()).hexdigest() != JAR_SHA256:
                raise ValueError("Expected the pinned Centres 1.0 release jar")
            assert read_labels(jar, path, len(expected)) == expected


def check_fixed_rung_mark():
    _, base = cage(*prism(5))
    layers = ([12, 12, 13, 12, 12], [13, 12, 12, 12, 13])
    mol, observed = check_molecule(base, layers)
    assert observed == "S"
    for policy in ("effective", "zero"):
        words = carrier_keys(mol, 0, (4, 1), policy=policy)
        assert first_difference(*words) == (-1, 2)
    direct = compare_carriers(mol, 0, (4, 1))
    assert (direct.sign, direct.phase) == (-1, "recursive sort")
    if os.environ.get("CENTRES_JAR"):
        stock = stock_carriers(mol, 0, (4, 1))
        assert (stock.before, stock.after) == (0, -1), stock


def check_remote_shells():
    rng = Random(510238)
    count = 0
    for n in (3, 5, 6, 7, 8, 9, 10):
        _, base = cage(*prism(n))
        limit = (n - 1) // 2
        center = n - 1
        for own in (0, 1):
            for shell in (limit, limit + 1):
                for back, forward in (((13, 12), (0, 14)), ((0, 14), (13, 12)), ((13, 12), (12, 13))):
                    layers = [[rng.choice(MASSES) for _ in range(n)] for _ in range(2)]
                    for crossing in (0, 1):
                        word = layers[own ^ crossing]
                        for offset in range(1, limit + 1):
                            left, right = (center - offset) % n, (center + offset) % n
                            if offset + crossing < shell:
                                word[left] = word[right]
                            elif offset + crossing == shell:
                                word[left], word[right] = back[crossing], forward[crossing]
                    check_molecule(base, layers, own, center)
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    if rdBase.rdkitVersion != "2025.09.6":
        raise SystemExit(f"Expected RDKit 2025.09.6, found {rdBase.rdkitVersion}")
    check_fixed_rung_mark()
    check_pentagon()
    check_cube()
    check_cube_shells()
    remote = check_remote_shells()
    print(f"Four carbon masses: 256 pentagonal rows, 4096 cubane axis assignments, "
          f"256 complete cubane shell patterns and {remote} remote-shell controls agree.")
