"""Independent molfiles for the two paths to CHD donors on a cycloalkylidene."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_figure14_regeneration import LAUNCHER, REPLAY, pinned
from check_rule3_terminal_pair import render


def add_ring(n, marks, atoms, xyz, singles, isotopes, right=False, fluorine=False):
    ring = []
    for i in range(n):
        j = min(i, n - i)
        y = j * (n - 2 * j) * (1 if i <= n // 2 else -1)
        x = 1 + j if right else -j
        v = len(atoms)
        ring.append(v)
        atoms.append("C")
        xyz.append((x, y, 0))
        if i:
            sign = marks.get(i, 1)
            singles.extend([(v, v + 1), (v, v + 2)])
            atoms.extend(["F" if fluorine and i in marks else "H", "H"])
            xyz.extend([(x, y, sign), (x, y, -sign)])
            if i in marks and not fluorine:
                isotopes.append((v + 2, 2))
    singles.extend(zip(ring, ring[1:] + ring[:1], strict=True))
    return ring[0]


def molfile(n: int, marks: dict[int, int], fluorine: bool = False) -> str:
    atoms = ["F", "C", "H"]
    xyz = [(2, 1, 0), (1, 0, 0), (2, -1, 0)]
    singles, isotopes = [(0, 1), (1, 2)], []
    root = add_ring(n, marks, atoms, xyz, singles, isotopes, fluorine=fluorine)
    return render(atoms, xyz, singles, [(1, root)], isotopes)


def coupled_molfile(n, sites, left, right):
    atoms, xyz, singles, isotopes = [], [], [], []
    a = add_ring(n, dict(zip(sites, left, strict=True)), atoms, xyz, singles, isotopes)
    b = add_ring(n, dict(zip(sites, right, strict=True)), atoms, xyz, singles, isotopes, right=True)
    return render(atoms, xyz, singles, [(a, b)], isotopes)


def add_pendants(n, mask, centre, reflected, atoms, xyz, singles, isotopes, sites=None):
    if sites is None:
        sites = (n // 2,)
    hand_bits = {site: k for k, site in enumerate((0, *sites))}
    parents = []
    for arm in range(2):
        ring = list(range(len(atoms), len(atoms) + n))
        parents.append(ring[0] + 1)
        singles.append((centre, ring[0]))
        singles.extend(zip(ring, ring[1:] + ring[:1], strict=True))
        for i in range(n):
            d = min(i, n - i)
            y = (1 if i <= n // 2 else -1) * d * (n - 2 * d)
            atoms.append("C")
            xyz.append((3+d if reflected else -1-d, (1 if arm == 0 else -1) * (n*n+1) + y, 0))
        for i, v in enumerate(ring):
            x, y, _ = xyz[v]
            chd = i in sites
            neg = i in hand_bits and mask & (1 << (len(hand_bits) * arm + hand_bits[i]))
            z = -1 if neg else 1
            for height in ((z,) if i == 0 else (z, -z)):
                if chd and height == z:
                    isotopes.append((len(atoms)+1, 2))
                singles.append((v, len(atoms)))
                atoms.append("H")
                xyz.append((x, y, height))
    return parents


def equidistant_molfile(n: int, mask: int, *, methyl=False, labelled=(True, True)):
    """Write bare ring carbons first, then the H/D sites in each ring."""
    atoms = ["F", "C", "H", "C"]
    f = -1 if mask & 16 else 1
    xyz = [(3, f, 0), (2, 0, 0), (3, -f, 0), (0, 0, 0)]
    singles, isotopes = [(0, 1), (1, 2)], []
    parents = add_pendants(n, mask, 3, False, atoms, xyz, singles, isotopes)
    if methyl:
        for v in [0, *(atom - 1 for atom, _ in isotopes)]:
            atoms[v] = "C"
            x, y, z = xyz[v]
            for dx, dy in [(1, 0), (0, 1), (-1, -1)]:
                singles.append((v, len(atoms)))
                atoms.append("H")
                xyz.append((x + dx, y + dy, z + 1))
        isotopes = []
    else:
        isotopes = [entry for entry, keep in zip(isotopes, labelled, strict=True) if keep]
    return render(atoms, xyz, singles, [(1, 3)], isotopes), parents


def four_pendant_molfile(n: int, bits: int):
    atoms, xyz = ["C", "C"], [(0, 0, 0), (2, 0, 0)]
    singles, isotopes, parents = [], [], []
    for side in range(2):
        local = (bits >> (2 * side)) & 3
        mask = 2 * (local & 1) + 4 * (local & 2)
        parents.extend(add_pendants(n, mask, side, bool(side), atoms, xyz, singles, isotopes))
    return render(atoms, xyz, singles, [(0, 1)], isotopes), parents


def adjacent_state(bits: int) -> int:
    """Ascending priority: equal S, equal R, pseudo s, pseudo r.

    With the three H/D positions above the polygon, the short-path
    signed volumes are R, R, S in attachment, first, second order.
    """
    parent, first, second = (bool(bits & (1 << i)) for i in range(3))
    if first == second:
        return 3 if parent == first else 2
    return 0 if first else 1


def adjacent_bond(mask: int) -> str:
    left, right = adjacent_state(mask & 7), adjacent_state(mask >> 3)
    if left == right:
        return ""
    bond = "Z" if left > right else "E"
    return bond.lower() if max(left, right) < 2 else bond


def expected(signs: tuple[int, ...]) -> str:
    if not signs:
        return ""
    # Positive z gives R on the forward traversal for this polygon. At
    # the same atom the backwards traversal interchanges the two C rays.
    forward = signs
    backward = tuple(-s for s in reversed(signs))
    left = tuple(s == forward[0] for s in forward)
    right = tuple(s == backward[0] for s in backward)
    if left != right:
        return "Z" if left > right else "E"
    if forward[0] == backward[0]:
        return ""
    return "z" if forward[0] == 1 else "e"


def main() -> None:
    jar = pinned(REPLAY / "jmol.jar", "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07")
    source = pinned(REPLAY / "sources.jar", "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        launcher = directory / LAUNCHER
        launcher.parent.mkdir(parents=True)
        with ZipFile(source) as archive:
            launcher.write_bytes(archive.read(LAUNCHER))
        script, answers = [], []
        counts: Counter[str] = Counter()

        def record(n, sites, signs, fluorine=False, constitutional=None):
            name = f"ring-{len(answers)}"
            (directory / f"{name}.mol").write_text(molfile(n, dict(zip(sites, signs, strict=True)), fluorine))
            script.extend([f'load "{name}.mol"', "calculate chirality",
                           f'print "RING {name} [" + {{atomno=2}}.chirality + "]"'])
            label = expected(signs) if constitutional is None else constitutional
            answers.append(f"RING {name} [{label}]")
            return label

        panel = [(n, (n // 2,)) for n in range(4, 17, 2)]
        panel += [(n, (1, n - 1)) for n in range(3, 11)]
        panel += [(n, tuple(range(1, n))) for n in (5, 6, 7, 8)]
        for n, sites in panel:
            for signs in product((1, -1), repeat=len(sites)):
                counts[record(n, sites, signs)] += 1
        for n in (4, 6, 8):
            record(n, (), ())
            for site, label in [(1, "Z"), (n - 1, "E")]:
                for sign in (1, -1):
                    record(n, (site,), (sign,), constitutional=label)
            for sign in (1, -1):
                record(n, (n // 2,), (sign,), fluorine=True)
        coupled = Counter()
        for n, sites in [(4, (2,)), (5, (1, 4)), (6, (1, 3, 5))]:
            for a, b in product(product((1, -1), repeat=len(sites)), repeat=2):
                name = f"coupled-{len(answers)}"
                (directory / f"{name}.mol").write_text(coupled_molfile(n, sites, a, b))
                script.extend([f'load "{name}.mol"', "calculate chirality",
                               f'print "RING {name} [" + {{atomno=1}}.chirality + "]"'])
                # The right polygon is an x reflection. The same +z
                # placement therefore exchanges its forward auxiliary hands.
                l, r = expected(a), expected(tuple(-z for z in b))
                label = ""
                if l and r:
                    cis = (l.lower() == "z") == (r.lower() == "z")
                    label = "Z" if cis else "E"
                    if l.islower() != r.islower():
                        label = label.lower()
                answers.append(f"RING {name} [{label}]")
                coupled[label] += 1
        for n in (4, 6, 8, 10):
            for mask in range(32):
                name = f"pendant-{n}-{mask}"
                mol, (a, b) = equidistant_molfile(n, mask)
                (directory / f"{name}.mol").write_text(mol)
                r_left = bool(mask & 1) == bool(mask & 2)
                r_right = bool(mask & 4) == bool(mask & 8)
                bond = "" if r_left == r_right else "Z" if r_left != bool(mask & 16) else "E"
                parents = ("r" if r_left else "s") + ("r" if r_right else "s")
                script.extend([f'load "{name}.mol"', "calculate chirality",
                               f'print "RING {name} [" + {{atomno=2}}.chirality + "] "'
                               f' + {{atomno={a}}}.chirality + {{atomno={b}}}.chirality'])
                answers.append(f"RING {name} [{bond}] {parents}")
        for n in (4, 6):
            for mask in range(16):
                name = f"four-rings-{n}-{mask}"
                mol, parents = four_pendant_molfile(n, mask)
                (directory / f"{name}.mol").write_text(mol)
                hands = "".join("s" if mask & (1 << i) else "r" for i in range(4))
                a, b, c, d = hands
                bond = "" if a == b or c == d else "Z" if a == c else "E"
                readings = " + ".join(f"{{atomno={v}}}.chirality" for v in parents)
                script.extend([f'load "{name}.mol"', "calculate chirality",
                               f'print "RING {name} [" + {{atomno=1}}.chirality + "] " + {readings}'])
                answers.append(f"RING {name} [{bond}] {hands}")
        adjacent = Counter()
        for n in range(3, 9):
            for mask in range(64):
                name = f"adjacent-{n}-{mask}"
                atoms = ["F", "C", "H", "C"]
                xyz = [(3, 1, 0), (2, 0, 0), (3, -1, 0), (0, 0, 0)]
                singles, isotopes = [(0, 1), (1, 2)], []
                add_pendants(n, mask, 3, False, atoms, xyz, singles, isotopes, sites=(1, n-1))
                mol = render(atoms, xyz, singles, [(1, 3)], isotopes)
                (directory / f"{name}.mol").write_text(mol)
                script.extend([f'load "{name}.mol"', "calculate chirality",
                               f'print "RING {name} [" + {{atomno=2}}.chirality + "]"'])
                bond = adjacent_bond(mask)
                answers.append(f"RING {name} [{bond}]")
                adjacent[bond] += 1
        controls = []
        for mask, bond in [(0, ""), (2, "E"), (8, "Z"), (10, "")]:
            mol, _ = equidistant_molfile(4, mask, methyl=True)
            controls.append((f"methyl-{mask}", mol, bond))
        for tag, keep, bond in [("off", (False, False), ""), ("left", (True, False), "Z"),
                                ("right", (False, True), "E")]:
            mol, _ = equidistant_molfile(6, 8, labelled=keep)
            controls.append((f"isotope-{tag}", mol, bond))
        for name, mol, bond in controls:
            (directory / f"{name}.mol").write_text(mol)
            script.extend([f'load "{name}.mol"', "calculate chirality",
                           f'print "RING {name} [" + {{atomno=2}}.chirality + "]"'])
            answers.append(f"RING {name} [{bond}]")
        # Reproduce the original 38-atom counterexample on its saved coordinates.
        source_mol = Path(__file__).parent / "random-rings/alkene-auxiliaries/equidistant-chd.mol"
        baseline = source_mol.read_text().splitlines()
        for swap_left, swap_right, bond, parents in [
            (False, False, "Z", "rs"), (True, True, "E", "sr"),
            (True, False, "", "ss"), (False, True, "", "rr"),
        ]:
            lines = baseline.copy()
            for swap, atom in [(swap_left, 14), (swap_right, 31)]:
                if swap:
                    # The four-line header precedes one-based atom indices.
                    a = atom + 3
                    lines[a], lines[a+1] = lines[a+1], lines[a]
            name = f"equidistant-{int(swap_left)}{int(swap_right)}"
            (directory / f"{name}.mol").write_text("\n".join(lines) + "\n")
            script.extend([f'load "{name}.mol"', "calculate chirality",
                           f'print "RING {name} [" + {{atomno=1}}.chirality + "] "'
                           ' + {atomno=5}.chirality + {atomno=22}.chirality'])
            answers.append(f"RING {name} [{bond}] {parents}")
        (directory / "read.spt").write_text("\n".join([*script, 'print "RING_DONE"']))
        run = subprocess.run(["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jar),
                              str(launcher), "-nos", "read.spt"], cwd=directory, check=True, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        observed = [line for line in run.stdout.splitlines() if line.startswith("RING")]
        for want, got in zip([*answers, "RING_DONE"], observed, strict=True):
            if want != got:
                raise ValueError(f"Expected {want}, observed {got}")
    print(f"Jmol matched {sum(adjacent.values())} adjacent-CHD configurations: {dict(adjacent)}")
    print("Jmol matched the four methyl analogues and three isotope removal controls.")
    print("Jmol matched all four attachment descriptors and the bond on 32 four-ring configurations.")
    print("Jmol matched both attachment centres and the alkene on 128 placements and the four saved geometries.")
    print(f"Jmol matched {sum(coupled.values())} bi(cycloalkylidene) configurations: {dict(coupled)}")
    print(f"Jmol matched {sum(counts.values())} CHD configurations and 21 H/H, F/H or asymmetric isotope controls: {dict(counts)}")


if __name__ == "__main__":
    main()
