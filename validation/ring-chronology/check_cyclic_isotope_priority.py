"""Check cyclic stock Rule 2 comparisons at one carbon bearing three imine ligands.

Use --centres-jar to replay every comparison in the pinned Java release. Use
--table to write the measured three-arm cycles and their connection-table orders.
The mass profiles specify both ring carbons adjacent to the imine carbon.
"""
import argparse
import csv
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
from random import Random
import sys

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from centres_isotope_order import compare_many
from fresh_isotope_priority import compare_carriers


PROFILES = tuple(combinations_with_replacement((0, 12, 13, 14), 2))
# Between the two adjacent CH sites. The six-membered control is a quinone imine.
RING_MIDDLE = {3: "=", 5: "=CC=", 6: "=CC(=O)C="}
N_COPY = "N-copy"
# Ranks of the pinned masses. Missing 14C uses the integer 14, below natural N.
WEIGHT_ORDER = {12: 0, 0: 1, 13: 2, 14: 3, N_COPY: 4}
REFERENCE = ((0, 0), (0, 12), (13, 13))


def expected_row(profile):
    """Shallow order after the constitutional stages put both genuine CHs first."""
    high, low = sorted(profile, key=WEIGHT_ORDER.__getitem__, reverse=True)
    # Insertion of the last, unspecified N copy stops at an unspecified carbon.
    if low == 0:
        return high, low, N_COPY
    if high == 0:
        return high, N_COPY, low
    return N_COPY, high, low


def expected_sign(left, right):
    for a, b in zip(expected_row(left), expected_row(right)):
        if a == b or {a, b} == {0, N_COPY}:
            continue
        return 1 if WEIGHT_ORDER[a] > WEIGHT_ORDER[b] else -1
    return 0


def molecule(size, profiles):
    def carbon(mass):
        return f"[{mass}CH]" if mass else "C"

    def arm(profile):
        a, b = profile
        return f"N=C1{carbon(a)}{RING_MIDDLE[size]}{carbon(b)}1"

    smiles = "C" + "".join(f"({arm(p)})" for p in profiles) + "c1ccccn1"
    mol = Chem.MolFromSmiles(smiles)
    Chem.Kekulize(mol, clearAromaticFlags=True)
    ports = tuple(n.GetIdx() for n in mol.GetAtomWithIdx(0).GetNeighbors()
                  if n.GetAtomicNum() == 7)
    return Chem.AddHs(mol), 0, ports, smiles


def reordered(mol, focus, ports, trial):
    """Relabel atoms and vary the order and stored directions of bonds."""
    if not trial:
        return mol, focus, ports
    rng = Random(20261210 + trial)
    atoms = list(range(mol.GetNumAtoms()))
    bonds = list(mol.GetBonds())
    if trial == 1:
        atoms.reverse()
        bonds.reverse()
    else:
        rng.shuffle(atoms)
        rng.shuffle(bonds)
    rw = Chem.RWMol()
    index = {i: rw.AddAtom(Chem.Atom(mol.GetAtomWithIdx(i))) for i in atoms}
    for bond in bonds:
        a, b = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        if trial == 1 or rng.randrange(2):
            a, b = b, a
        rw.AddBond(index[a], index[b], bond.GetBondType())
    result = rw.GetMol()
    Chem.SanitizeMol(result, sanitizeOps=(Chem.SanitizeFlags.SANITIZE_ALL
                                          ^ Chem.SanitizeFlags.SANITIZE_SETAROMATICITY))
    return result, index[focus], tuple(index[i] for i in ports)


def run(stock, jar, table):
    cases, signs, evidence = [], [], []

    def check(specimen, ports, left, right):
        mol, focus = specimen
        want = expected_sign(left, right)
        reading = compare_carriers(mol, focus, ports)
        if reading.sign != want or reading.rule != ("2" if want else None):
            raise AssertionError((left, right, ports, want, reading))
        if want and (reading.phase != "shallow sort" or reading.first.sphere != 3):
            raise AssertionError(("Expected a sphere-III shallow comparison", reading))
        if stock:
            cases.append((mol, focus, ports))
        signs.append(want)
        return want

    triangles = []
    for a, b, c in combinations(PROFILES, 3):
        ab, bc, ca = expected_sign(a, b), expected_sign(b, c), expected_sign(c, a)
        if ab and ab == bc == ca:
            triangles.append((a, b, c) if ab == 1 else (a, c, b))
    if len(triangles) != 19 or REFERENCE not in triangles:
        raise AssertionError(triangles)

    for size in RING_MIDDLE:
        for a in PROFILES:
            for b in PROFILES:
                mol, focus, ports, _ = molecule(size, (a, b, (0, 0)))
                check((mol, focus), ports[:2], a, b)

        for profiles in triangles:
            mol, focus, ports, smiles = molecule(size, profiles)
            trials = 18 if profiles == REFERENCE else 1
            for trial in range(trials):
                m, root, p = reordered(mol, focus, ports, trial)
                for i, j in permutations(range(3), 2):
                    sign = check((m, root), (p[i], p[j]), profiles[i], profiles[j])
                    if sign != (1 if (j - i) % 3 == 1 else -1):
                        raise AssertionError((size, profiles, trial, i, j, sign))
            names = [" / ".join(f"{mass}C" if mass else "natural C" for mass in prof)
                     for prof in profiles]
            evidence.append((size, *names, "A>B, B>C, C>A", trials, 6 * trials, smiles))

    if stock:
        for i, (reading, want) in enumerate(zip(compare_many(cases, centres_jar=jar),
                                                signs, strict=True)):
            if (reading.before, reading.after) != (0, want):
                mol, focus, ports = cases[i]
                raise AssertionError((Chem.MolToSmiles(mol), focus, ports, want, reading))

    if table is not None:
        with table.open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(("ring_size", "arm_A", "arm_B", "arm_C", "measured_priority",
                             "connection_table_orders", "directed_comparisons", "SMILES_A_B_C"))
            writer.writerows(evidence)
    engine = "native and pinned Centres" if stock else "native"
    print(f"{len(signs)} {engine} comparisons passed. All 100 ordered isotope-profile pairs "
          f"and 19 strict three-arm cycles were checked for each of {tuple(RING_MIDDLE)} ring sizes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", action="store_true", help="use stock Centres with CENTRES_JAR")
    parser.add_argument("--centres-jar", type=Path, help="also run the pinned Centres release")
    parser.add_argument("--table", type=Path, help="write one TSV row per realized three-arm cycle")
    args = parser.parse_args()
    run(args.stock or args.centres_jar is not None, args.centres_jar, args.table)
