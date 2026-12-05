"""Check both ring alkenes and the terminal vinyl group against pinned Jmol."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_figure14_regeneration import LAUNCHER, REPLAY, pinned


def molfile(up: int, terminal: str, chains: tuple[int, int] | None) -> str:
    atoms = ["C", "O", "C", "O", "C", "C", "F", "H", "C", "H", "C", "H", "H", terminal]
    points = [(0, 0), (1, 1), (2, 0), (1, -1), (-1, 0), (3, 0), (-2, 1), (-2, -1),
              (4, up), (4, -up), (5, up), (4, 2 * up), (6, 2 * up), (6, 0)]
    single = [(0, 1), (1, 2), (2, 3), (3, 0), (4, 6), (4, 7), (5, 8), (5, 9),
              (8, 11), (10, 12), (10, 13)]
    double = [(0, 4), (2, 5), (8, 10)]
    xyz = [(x, y, 0.0) for x, y in points]
    if chains is not None:
        atoms[12:14] = ["C", "C"]
        backbone = []
        for root, length, direction in [(12, chains[0], up), (13, chains[1], -up)]:
            previous = root
            for _ in range(length - 1):
                following = len(atoms)
                x, y, z = xyz[previous]
                atoms.append("C")
                xyz.append((x + 1, y + direction, z))
                single.append((previous, following))
                backbone.append((previous, 2))
                previous = following
            backbone.append((previous, 3))
        for carbon, count in sorted(backbone):
            x, y, _ = xyz[carbon]
            for dx, dy, z in [(0, 0.3, 1), (0, 0.3, -1), (0.75, -0.5, 0)][:count]:
                single.append((carbon, len(atoms)))
                atoms.append("H")
                xyz.append((x + dx, y + dy, z))
    return render(atoms, xyz, single, double)


def isotope_molfile(up: int, left: int | None, right: int | None) -> str:
    lines = molfile(up, "H", None).splitlines()
    # Replace the fluorine at the written reference by hydrogen. MDL atom
    # indices 7 and 8 now denote the two H ligands of the same alkene carbon.
    lines[10] = lines[10][:31] + "H  " + lines[10][34:]
    labels = [(atom, mass) for atom, mass in [(7, left), (8, right)] if mass is not None]
    if labels:
        lines.insert(-1, f"M  ISO{len(labels):3}" + "".join(f"{atom:4}{mass:4}" for atom, mass in labels))
    return "\n".join(lines) + "\n"


def chiral_molfile(first: int, second: int, element: str | None = None, spacers: int = 0,
                   protium_sites: tuple[int, ...] = (), branch_rows: tuple[tuple[int, ...], ...] = (),
                   distal_hands: tuple[int, int] | None = None,
                   twig_signs: tuple[int, ...] = (), twig_masses: tuple[int, ...] = ()) -> str:
    atoms = ["C", "O", "C", "O", "C", "C", "F", "H", "C", "H", "C", "H",
             "C", "C", "F", "Cl", "F", "Cl", "H", "H"]
    xyz = [(0, 0, 0), (1, 1, 0), (2, 0, 0), (1, -1, 0), (-1, 0, 0), (3, 0, 0),
           (-2, 1, 0), (-2, -1, 0), (4, 1, 0), (4, -1, 0), (5, 1, 0), (4, 2, 0),
           (6, 2, 0), (6, 0, 0), (6.2, 2, first), (6.2, 2, -first),
           (6.2, 0, second), (6.2, 0, -second), (7, 2.5, 0), (7, -0.5, 0)]
    single = [(0, 1), (1, 2), (2, 3), (3, 0), (4, 6), (4, 7), (5, 8), (5, 9),
              (8, 11), (10, 12), (10, 13), (12, 14), (12, 15), (13, 16), (13, 17),
              (12, 18), (13, 19)]
    isotope_labels = []
    if element is not None:
        low, high = {"H": (2, 3), "Br": (79, 81)}[element]
        for donor, direction, leaves in [(12, 1, (14, 15, 18)), (13, -1, (16, 17, 19))]:
            for index in (donor, *leaves):
                x, y, z = xyz[index]
                xyz[index] = (x + spacers, y + direction * spacers, z)
            for index in leaves:
                atoms[index] = element
            isotope_labels.extend([(leaves[0] + 1, low), (leaves[1] + 1, high)])
            single.remove((10, donor))
            previous = 10
            for step in range(1, spacers + 1):
                carbon = len(atoms)
                x, y = 5 + step, 1 + direction * step
                atoms.extend(["C", "H", "H"])
                xyz.extend([(x, y, 0), (x, y, 1), (x, y, -1)])
                single.extend([(previous, carbon), (carbon, carbon + 1), (carbon, carbon + 2)])
                previous = carbon
            single.append((previous, donor))
    twig_atoms = {0: (), 4: (14, 15, 16, 17), 6: (14, 15, 18, 16, 17, 19)}[len(twig_signs)]
    for donor, sign in zip(twig_atoms, twig_signs, strict=True):
        atoms[donor] = "C"
        px, py, pz = xyz[donor]
        start = len(atoms)
        atoms.extend(["F", "Cl", "H"])
        xyz.extend([(px + 1, py + 1, pz), (px + 1, py - 1, pz + sign), (px + 1, py - 1, pz - sign)])
        single.extend((donor, start + j) for j in range(3))
    if twig_masses:
        for index, mass in zip(range(len(twig_signs)), twig_masses, strict=True):
            if mass:
                isotope_labels.append((23 + 3 * index, mass))
    if distal_hands is not None:
        for donor, sign in zip((14, 16), distal_hands, strict=True):
            atoms[donor:donor + 2] = ["C", "H"]
            isotope_labels.append((donor + 2, 2))
            px, py, pz = xyz[donor]
            methyl = len(atoms)
            atoms.extend(["C", "H", "H"])
            xyz.extend([(px + 1, py + 1, pz), (px + 1, py - 1, pz + sign), (px + 1, py - 1, pz - sign)])
            single.extend((donor, methyl + j) for j in range(3))
            isotope_labels.append((methyl + 2, 2))
        for methyl in [20, 23]:
            px, py, pz = xyz[methyl]
            for dx, dy in ((1, 0), (0, 1), (0, -1)):
                single.append((methyl, len(atoms)))
                atoms.append("H")
                xyz.append((px + dx, py + dy, pz))
    for port, labels in enumerate(branch_rows, start=14):
        if not labels:
            atoms[port] = "H"
            isotope_labels.append((port + 1, 2))
            continue
        chain = [port]
        atoms[port] = "C"
        px, py, pz = xyz[port]
        for j in range(1, len(labels)):
            node = len(atoms)
            atoms.append("C")
            xyz.append((px + j / 2, py, pz * (j + 1)))
            single.append((chain[-1], node))
            chain.append(node)
        for j, (node, mass) in enumerate(zip(chain, labels, strict=True)):
            if mass:
                isotope_labels.append((node + 1, mass))
            px, py, pz = xyz[node]
            offsets = [(1, 0), (0, 1), (0, -1)] if j + 1 == len(chain) else [(1, 0), (0, 1)]
            for dx, dy in offsets:
                single.append((node, len(atoms)))
                atoms.append("H")
                xyz.append((px + dx, py + dy, pz))
    isotope_labels.extend((index, 1) for index in protium_sites)
    return render(atoms, xyz, single, [(0, 4), (2, 5), (8, 10)], isotope_labels)


def render(atoms, xyz, single, double, isotope_labels=()) -> str:
    lines = ["Rule 3 terminal pair", "  TetraStereo       3D", "",
             f"{len(atoms):3}{len(single) + len(double):3}  0  0  0  0            999 V2000"]
    for atom, (x, y, z) in zip(atoms, xyz, strict=True):
        lines.append(f"{x:10.4f}{y:10.4f}{z:10.4f} {atom:<3} 0  0  0  0  0  0  0  0  0  0  0  0")
    for order, bonds in [(1, single), (2, double)]:
        lines.extend(f"{a+1:3}{b+1:3}{order:3}  0" for a, b in bonds)
    if isotope_labels:
        lines.append(f"M  ISO{len(isotope_labels):3}" + "".join(f"{i:4}{mass:4}" for i, mass in isotope_labels))
    return "\n".join([*lines, "M  END", ""])


def main() -> None:
    jar = pinned(REPLAY / "jmol.jar", "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07")
    sources = pinned(REPLAY / "sources.jar", "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        launcher = directory / LAUNCHER
        launcher.parent.mkdir(parents=True)
        with ZipFile(sources) as archive:
            launcher.write_bytes(archive.read(LAUNCHER))
        commands, expected = [], []
        mixed_protium_variants = {}
        cases = [("H", None, ""), ("Cl", None, "Z"), ("MeMe", (1, 1), ""),
                 ("EtEt", (2, 2), ""), ("PentPent", (5, 5), ""), ("MeEt", (1, 2), "Z")]
        for up, (atom, chains, outer) in product([1, -1], cases):
            name = f"pair-{up}-{atom}"
            (directory / f"{name}.mol").write_text(molfile(up, atom, chains))
            commands.extend([f'load "{name}.mol"', "calculate chirality",
                             f'print "PAIR {name} [" + {{atomno=1}}.chirality + "," + '
                             '{atomno=3}.chirality + "," + {atomno=9}.chirality + "]"'])
            label = "Z" if up == 1 else "E"
            expected.append(f"PAIR {name} [{label},{label},{outer}]")
        donor_series = [(None, 0, ())]
        donor_series.extend(product(["H", "Br"], [0, 1, 3], [()]))
        donor_series.extend(product(["H"], [0, 1, 3], [(19,), (20,), (19, 20)]))
        for (element, spacers, protium), first, second in product(donor_series, [1, -1], [1, -1]):
            site_name = "-".join(map(str, protium)) or "ordinary"
            name = f"hands-{element}-{spacers}-{site_name}-{first}-{second}"
            (directory / f"{name}.mol").write_text(chiral_molfile(first, second, element, spacers, protium))
            commands.extend([f'load "{name}.mol"', "calculate chirality",
                             f'print "PAIR {name} [" + {{atomno=1}}.chirality + "," + '
                             '{atomno=3}.chirality + "," + {atomno=9}.chirality + "," + '
                             '{atomno=13}.chirality + "," + {atomno=14}.chirality + "]"'])
            outer = ("e" if first == 1 else "z") if first == second else ""
            left = "R" if first == 1 else "S"
            right = "S" if second == 1 else "R"
            chemistry = f"PAIR {name} [Z,Z,{outer},{left},{right}]"
            expected.append(chemistry)
            if len(protium) == 1:
                # P-92.3 gives H and 1H equal priority. Under the Hanson
                # proposal H outranks 1H, selecting the arm with ordinary H.
                ordinary = "Z" if protium == (19,) else "E"
                mixed_protium_variants[chemistry] = f"PAIR {name} [Z,Z,{ordinary},{left},{right}]"
        # Each pair below specifies the isotope labels along the two
        # outward chains and which chain is senior. An empty chain is D.
        chains = [((0,), (), True), ((0,), (13,), False), ((13,), (0,), True),
                  ((0, 0, 0), (0, 0, 13), False), ((13, 0, 0), (0, 0, 0, 0), False),
                  ((0, 13, 0), (0, 0, 14), True), ((0, 0), (0, 0), None)]
        row_sets = [((a, b, a, b), winner, False) for a, b, winner in chains]
        row_sets.append((((0, 0), (0, 13), (0, 0), (0, 0)), False, True))
        for (i, (rows, winner, one_sided)), first, second in product(enumerate(row_sets), [1, -1], [1, -1]):
            name = f"chains-{i}-{first}-{second}"
            (directory / f"{name}.mol").write_text(chiral_molfile(first, second, branch_rows=rows))
            commands.extend([f'load "{name}.mol"', "calculate chirality",
                             f'print "PAIR {name} [" + {{atomno=1}}.chirality + "," + '
                             '{atomno=3}.chirality + "," + {atomno=9}.chirality + "," + '
                             '{atomno=13}.chirality + "," + {atomno=14}.chirality + "]"'])
            left = "" if winner is None else "R" if (first < 0) == winner else "S"
            right = "" if winner is None or one_sided else "S" if (second < 0) == winner else "R"
            outer = "E" if one_sided else "" if left == right else "e" if left == "R" else "z"
            expected.append(f"PAIR {name} [Z,Z,{outer},{left},{right}]")
        for x, y, u, v in product([1, -1], repeat=4):
            name = f"strand-{x}-{y}-{u}-{v}"
            (directory / f"{name}.mol").write_text(chiral_molfile(x, y, distal_hands=(u, v)))
            atoms_to_read = [1, 3, 9, 13, 15, 14, 17]
            fields = ' + "," + '.join(f'{{atomno={i}}}.chirality' for i in atoms_to_read)
            commands.extend([f'load "{name}.mol"', "calculate chirality", f'print "PAIR {name} [" + {fields} + "]"'])
            s, h = ("S" if x == 1 else "R"), ("R" if u == 1 else "S")
            t, k = ("R" if y == 1 else "S"), ("R" if v == 1 else "S")
            if (s == h) != (t == k):
                target = "E" if s == h else "Z"
            else:
                target = "" if s == t else "e" if s == "R" else "z"
            expected.append(f"PAIR {name} [Z,Z,{target},{s},{h},{t},{k}]")
        for up, masses in product([1, -1], [(2, None), (None, 2), (2, 3), (2, 2)]):
            left, right = masses
            name = f"isotope-{up}-{left}-{right}"
            (directory / f"{name}.mol").write_text(isotope_molfile(up, left, right))
            commands.extend([f'load "{name}.mol"', "calculate chirality",
                             f'print "PAIR {name} [" + {{atomno=1}}.chirality + "," + '
                             '{atomno=3}.chirality + "," + {atomno=9}.chirality + "]"'])
            label = "" if left == right else "Z" if (up == 1) == ((left or 1) > (right or 1)) else "E"
            expected.append(f"PAIR {name} [{label},{label},]")
        # Opposite hands in an equivalent pair make its parent pseudoasymmetric.
        forks = []
        for i, signs in enumerate(product([1, -1], repeat=4)):
            name = f"fork-{i}"
            (directory / f"{name}.mol").write_text(chiral_molfile(1, 1, twig_signs=signs))
            fields = ' + "," + '.join(f'{{atomno={j}}}.chirality' for j in [9, 13, 14, 15, 16, 17, 18])
            commands.extend([f'load "{name}.mol"', "calculate chirality", f'print "FORK {name} [" + {fields} + "]"'])
            a, b, c, d = signs
            left = "" if a == b else "r" if a == 1 else "s"
            right = "" if c == d else "s" if c == 1 else "r"
            if bool(left) != bool(right):
                label = "E" if left else "Z"
            elif left != right:
                label = "E" if left == "r" else "Z"
            elif not left and a != c:
                label = "z" if a == 1 else "e"
            else:
                label = ""
            hands = ["S" if h == 1 else "R" for h in signs]
            forks.append(f"FORK {name} [" + ",".join([label, left, right, *hands]) + "]")
        for i, signs in enumerate(product([1, -1], repeat=6)):
            name = f"triple-fork-{i}"
            (directory / f"{name}.mol").write_text(chiral_molfile(1, 1, twig_signs=signs))
            fields = ' + "," + '.join(f'{{atomno={j}}}.chirality' for j in [9, 13, 14, 15, 16, 19, 17, 18, 20])
            commands.extend([f'load "{name}.mol"', "calculate chirality", f'print "FORK {name} [" + {fields} + "]"'])
            left_r, right_r = signs[:3].count(-1), signs[3:].count(-1)
            left_like, right_like = max(left_r, 3 - left_r), max(right_r, 3 - right_r)
            if left_like != right_like:
                label = "E" if left_like > right_like else "Z"
            elif (left_r >= 2) != (right_r >= 2):
                label = "e" if left_r >= 2 else "z"
            else:
                label = ""
            hands = ["S" if h == 1 else "R" for h in signs]
            forks.append(f"FORK {name} [" + ",".join([label, "", "", *hands]) + "]")
            # The coordinates are identical. Distinct H/D/T substituents order
            # the three sibling rays, and make the two fork carbons S and R.
            name = f"isotope-fork-{i}"
            (directory / f"{name}.mol").write_text(chiral_molfile(1, 1, twig_signs=signs, twig_masses=(0, 2, 3) * 2))
            commands.extend([f'load "{name}.mol"', "calculate chirality", f'print "FORK {name} [" + {fields} + "]"'])
            left_word = [h == "S" for h in reversed(hands[:3])]
            right_word = [h == "R" for h in reversed(hands[3:])]
            label = "E" if left_word > right_word else "Z" if left_word < right_word else "z"
            forks.append(f"FORK {name} [" + ",".join([label, "S", "R", *hands]) + "]")
            for pair_high, masses in [(False, (0, 0, 2)), (True, (2, 2, 0))]:
                name = f"partial-fork-{i}-{pair_high}"
                (directory / f"{name}.mol").write_text(chiral_molfile(
                    1, 1, twig_signs=signs, twig_masses=masses * 2))
                commands.extend([f'load "{name}.mol"', "calculate chirality",
                                 f'print "FORK {name} [" + {fields} + "]"'])
                ranks, seeds, parents = [], [], []
                for left, group in [(True, hands[:3]), (False, hands[3:])]:
                    mixed = group[0] != group[1]
                    r = mixed and (left == (group[0] == "R"))
                    parents.append(("r" if r else "s") if mixed else "")
                    ranks.append((mixed, group[:2].count(group[2]), r))
                    seeds.append(group[0] if pair_high and not mixed else group[2])
                if ranks[0] != ranks[1]:
                    label = "E" if ranks[0] > ranks[1] else "Z"
                elif seeds[0] != seeds[1]:
                    label = "e" if seeds[0] == "R" else "z"
                else:
                    label = ""
                forks.append(f"FORK {name} [" + ",".join([label, *parents, *hands]) + "]")
        (directory / "read.spt").write_text("\n".join([*commands, 'print "PAIR_DONE"']))
        result = subprocess.run(
            ["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jar), str(launcher), "-nos", "read.spt"],
            cwd=directory, check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=90,
        )
        actual_forks = [line for line in result.stdout.splitlines() if line.startswith("FORK ")]
        if actual_forks != forks:
            raise ValueError(f"Equivalent-twig Jmol readings differ: {actual_forks}")
        actual = [line for line in result.stdout.splitlines() if line.startswith("PAIR")]
        if len(actual) != len(expected) + 1 or actual[-1] != "PAIR_DONE":
            raise ValueError("Incomplete Jmol output")
        for chemistry, reading in zip(expected, actual[:-1], strict=True):
            pinned_reading = mixed_protium_variants.get(chemistry, chemistry)
            if reading != pinned_reading:
                raise ValueError(f"Chemical expectation {chemistry}, pinned {pinned_reading}, observed {reading}")
    print("Both H/H/D and D/D/H: Jmol gave 48 ordinary descriptors, eight sequence descriptors and eight ties per series.")
    print("H/D/T sibling priorities: Jmol gave 28 E, 28 Z and eight seqCis, with S/R at the forks.")
    print("Three equivalent twigs: Jmol gave 24 ordinary descriptors, 20 sequence descriptors and 20 ties.")
    print("Equivalent-twig probe: Jmol gave ten ordinary descriptors, two sequence descriptors and four ties.")
    print("Jmol agreed on 372 of 396 bond readings across 132 coordinate tables.")
    print("All 256 queried donor sites agreed, including the unassigned sites on identical chains.")
    print("The 24 one-sided H/protium vinyl queries gave ordinary Z (left label) or E (right label) in pinned Jmol.")


if __name__ == "__main__":
    main()
