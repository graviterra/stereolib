"""Compare mixed C/H prism mass words with explicit-H molecular assignments."""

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
from fresh_isotope_priority import compare_carriers
from prism_isotope_descriptors import prism_joint_mass_descriptors, prism_mass_descriptors
from prism_joint_isotopes import joint_prism_descriptors


def labelled(base, words):
    mol = Chem.Mol(base)
    for i, (carbon, hydrogen) in enumerate(zip(words[0] + words[1], words[2] + words[3])):
        atom = mol.GetAtomWithIdx(i)
        h, = (a for a in atom.GetNeighbors() if a.GetAtomicNum() == 1)
        atom.SetIsotope(carbon)
        h.SetIsotope(hydrogen)
    return mol


def check_reversal():
    _, base = cage(*prism(5))
    expected = {}
    with TemporaryDirectory() as directory:
        sdf = Path(directory) / "pentaprismane.sdf"
        with Chem.SDWriter(str(sdf)) as writer:
            for mass, word, sign, phase, element in (
                (0, "SSSRRSSRRS", -1, "recursive sort", 6),
                (1, "SSSRRSSRRS", -1, "shallow sort", 1),
                (2, "RSSRRSSRRS", 1, "shallow sort", 1),
            ):
                words = ([0, 0, 13, 0, 0], [0, 0, 0, 0, 13], [0, 0, 0, 0, mass], [0]*5)
                mol = labelled(base, words)
                title = f"lower4-H{mass}"
                mol.SetProp("_Name", title)
                assert "".join(joint_prism_descriptors(*words)) == full_word(mol, 10) == word
                order = compare_carriers(mol, 0, (4, 1))
                assert (order.rule, order.sign, order.phase) == ("2", sign, phase), order
                assert (order.first.sphere, order.first.element) == (2, element), order
                writer.write(mol)
                expected[title] = " ".join(f"{i}{c}" for i, c in enumerate(word, 1))
        if jar := os.environ.get("CENTRES_JAR"):
            if sha256(Path(jar).read_bytes()).hexdigest() != JAR_SHA256:
                raise ValueError("Expected the pinned Centres 1.0 release jar")
            assert read_labels(jar, sdf, len(expected)) == expected


def check_shells():
    """Force every nonempty combination of changes at every accessible sphere."""
    rng = Random(7315826)
    total = 0
    for n in (3, 5, 6, 7, 8):
        _, base = cage(*prism(n))
        m = (n-1)//2
        for sphere in range(1, m+3):
            offsets = (sphere, sphere-1, sphere-1, sphere-2)
            channels = [i for i, r in enumerate(offsets) if 1 <= r <= m]
            for signs in product((-1, 0, 1), repeat=len(channels)):
                if not any(signs):
                    continue
                face, j = total % 2, rng.randrange(n)
                # Draw a nonuniform reflected background for all four labels.
                # Even antipodes and the focus column are fixed independently.
                words = []
                for k in range(4):
                    alphabet = (12, 0, 13, 14) if k < 2 else (1, 0, 2, 3)
                    w = [rng.choice(alphabet) for _ in range(n)]
                    for r in range(1, m+1):
                        w[(j-r) % n] = w[(j+r) % n]
                    words.append(w)
                for channel, sign in zip(channels, signs):
                    if sign:
                        w = words[(face, 1-face, 2+face, 3-face)[channel]]
                        left, right = (j-offsets[channel]) % n, (j+offsets[channel]) % n
                        low, high = (0, 13) if channel < 2 else (1, 2)
                        w[left], w[right] = (high, low) if sign > 0 else (low, high)
                predicted = joint_prism_descriptors(*words)[face][j]
                mol = labelled(base, words)
                index = n*face+j
                rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=[index], maxRecursiveIterations=25_000_000)
                assert mol.GetAtomWithIdx(index).GetProp("_CIPCode") == predicted, (n, sphere, signs, words)
                total += 1
        if n <= 5:
            # Unrestricted molecular assignment checks the retained-entry
            # hand on both faces, including explicit heavy hydrogens.
            words = ([13]+[0]*(n-1), [12]*n, [2]*n, [3]+[1]*(n-1))
            expected = "rRSrSR" if n == 3 else "sRRSSsSSRR"
            assert "".join(joint_prism_descriptors(*words)) == full_word(labelled(base, words), 2*n) == expected
    return total


def check_inputs():
    rng = Random(91817)
    for n in (3, 4, 5, 6, 31, 256):
        carbon = [[rng.choice((12, 0, 13, 14)) for _ in range(n)] for _ in range(2)]
        natural = [0]*n
        assert prism_joint_mass_descriptors(*(iter(w) for w in (*carbon, natural, natural))) == prism_mass_descriptors(*carbon)
        if n != 4:
            assert joint_prism_descriptors(*carbon, [2]*n, [1]*n) == prism_mass_descriptors(*carbon)
    assert prism_joint_mass_descriptors([0,13,0,0], [0]*4, [2,0,0,0], [0]*4) == ("rrRS", "RSss")
    for words in (([0]*4,)*4, ([0]*2,)*4, ([0]*3,)*3 + ([0]*5,),
                  ([0]*3,)*3 + ([0, -1, 0],), ([False]*3,)*4):
        try:
            joint_prism_descriptors(*words)
        except ValueError:
            continue
        raise AssertionError(f"Invalid input accepted: {words!r}")


if __name__ == "__main__":
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        raise SystemExit("Use RDKit 2025.09.6 with assertions enabled")
    check_inputs()
    check_reversal()
    count = check_shells()
    print(f"{count} forced shell comparisons, two reflected prisms and three pentaprismane controls agree.")
