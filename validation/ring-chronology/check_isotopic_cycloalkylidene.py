"""Read the ring-size/13C-position series from independently built Jmol molfiles."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_figure14_regeneration import LAUNCHER, REPLAY, pinned
from check_rule3_terminal_pair import render


def cycloalkylidene(n: int, position: int, first: int, second: int, methyl: bool) -> str:
    # The ring carbons come first in this writer; atom 1 in each molfile
    # is the ring alkene carbon, followed by its cyclic neighbors in order.
    atoms = ["C"] * n
    xyz = [(0, 0, 0)]
    for step in range(1, n):
        sign = (2 * step < n) - (2 * step > n)
        xyz.append((-min(step, n - step), sign, 0))
    single = [(k, (k + 1) % n) for k in range(n)]
    isotopes = [(position + 1, 13)] if position else []
    exo = len(atoms)
    atoms.append("C")
    xyz.append((1, 0, 0))
    for side, hand in [(1, first), (-1, second)]:
        donor = len(atoms)
        atoms.extend(["C", "H", "H", "H"])
        xyz.extend([(2, side, 0), (2.2, side, hand), (2.2, side, -hand), (3, 1.5 * side, 0)])
        single.append((exo, donor))
        single.extend((donor, donor + leaf) for leaf in (1, 2, 3))
        if methyl:
            atoms[donor + 1] = "C"
            isotopes.append((donor + 3, 2))
        else:
            isotopes.extend([(donor + 2, 2), (donor + 3, 3)])
    if methyl:
        for site in (n + 2, n + 6):
            x, y, z = xyz[site]
            for dx, dy in ((1, 0), (0, 1), (0, -1)):
                single.append((site, len(atoms)))
                atoms.append("H")
                xyz.append((x + dx, y + dy, z))
    for site in range(1, n):
        x, y, _ = xyz[site]
        single.extend([(site, len(atoms)), (site, len(atoms) + 1)])
        atoms.extend(["H", "H"])
        xyz.extend([(x, y, 1), (x, y, -1)])
    return render(atoms, xyz, single, [(0, exo)], isotopes)


def main() -> None:
    jar = pinned(REPLAY / "jmol.jar", "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07")
    sources = pinned(REPLAY / "sources.jar", "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        launcher = directory / LAUNCHER
        launcher.parent.mkdir(parents=True)
        with ZipFile(sources) as archive:
            launcher.write_bytes(archive.read(LAUNCHER))
        script, expected = [], []
        for n in range(3, 11):
            for position, first, second, methyl in product(range(n), (1, -1), (1, -1), (False, True)):
                name = f"ring-{n}-{position}-{first}-{second}-{methyl}"
                (directory / f"{name}.mol").write_text(cycloalkylidene(n, position, first, second, methyl))
                script.extend([f'load "{name}.mol"', "calculate chirality",
                               f'print "RING {name} [" + {{atomno=1}}.chirality + "," + '
                               f'{{atomno={n + 2}}}.chirality + "," + {{atomno={n + 6}}}.chirality + "]"'])
                left = "R" if (first == 1) != methyl else "S"
                right = "S" if (second == 1) != methyl else "R"
                unique = position != 0 and 2 * position != n
                label = ""
                if unique and left != right:
                    label = "z" if (2 * position < n) == (left == "R") else "e"
                expected.append(f"RING {name} [{label},{left},{right}]")
        (directory / "read.spt").write_text("\n".join([*script, 'print "RING_DONE"']))
        result = subprocess.run(
            ["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jar), str(launcher), "-nos", "read.spt"],
            cwd=directory, check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        actual = [line for line in result.stdout.splitlines() if line.startswith("RING")]
        for answer, observed in zip([*expected, "RING_DONE"], actual, strict=True):
            if observed != answer:
                raise ValueError(f"Expected {answer}, observed {observed}")
    print(f"Jmol reproduced {len(expected)} cycloalkylidene bond outcomes and {2 * len(expected)} donor hands.")


if __name__ == "__main__":
    main()
