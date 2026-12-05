"""Read the exact coordinate export from CoreCopyControl.lean with pinned Jmol."""
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_figure14_regeneration import LAUNCHER, REPLAY, pinned


def graphs(path):
    name = None
    for line in path.read_text().splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "CASE":
            if name is not None:
                raise ValueError("Incomplete export before " + fields[1])
            name = fields[1]
            if not re.fullmatch(r"[a-zA-Z-]+", name):
                raise ValueError(name)
            atoms, bonds = [], []
        elif fields[0] == "A":
            atoms.append(tuple(map(int, fields[1:])))
        elif fields[0] == "B":
            bonds.append(tuple(map(int, fields[1:])))
        elif fields[0] == "D":
            yield name, atoms, bonds
            name = None
        elif fields[0] != "T":
            raise ValueError(line)
    if name is not None:
        raise ValueError("Incomplete final export")


def molfile(name, atoms, bonds):
    elements = {1: "H", 6: "C", 8: "O", 9: "F"}
    lines = [name, "  TetraStereo       3D", "", "  0  0  0     0  0            999 V3000",
             "M  V30 BEGIN CTAB", f"M  V30 COUNTS {len(atoms)} {len(bonds)} 0 0 0", "M  V30 BEGIN ATOM"]
    for i, (z, charge, x, y, w) in enumerate(atoms, 1):
        row = f"M  V30 {i} {elements[z]} {x/4} {y/4} {w/4} 0"
        lines.append(row + (f" CHG={charge}" if charge else ""))
    lines.extend(["M  V30 END ATOM", "M  V30 BEGIN BOND"])
    for i, (a, b, order) in enumerate(bonds, 1):
        lines.append(f"M  V30 {i} {order} {a+1} {b+1}")
    return "\n".join([*lines, "M  V30 END BOND", "M  V30 END CTAB", "M  END", ""])


def validated_graphs(path):
    """Require the complete panel emitted by CoreCopyControl.replay before Java."""
    cases = list(graphs(path))
    names = [name for name, _, _ in cases]
    expected = {name + suffix
                for suffix in ("", "-mirror")
                for name in ("neutral-Me", "neutral-F", "cation-Me", "cation-F",
                             "acyclic-opposite", "acyclic-equal")}
    if len(names) != len(set(names)):
        raise ValueError("Duplicate case in CoreCopyControl export")
    if set(names) != expected:
        raise ValueError(f"Incomplete CoreCopyControl panel: missing {sorted(expected - set(names))}, "
                         f"unexpected {sorted(set(names) - expected)}")
    if any(not atoms or not bonds for _, atoms, bonds in cases):
        raise ValueError("Empty molecular graph in CoreCopyControl export")
    return cases


def replay(path, directory):
    cases = validated_graphs(path)
    jar = pinned(REPLAY / "jmol.jar", "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07")
    src = pinned(REPLAY / "sources.jar", "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9")
    launcher = directory / LAUNCHER
    launcher.parent.mkdir(parents=True)
    with ZipFile(src) as archive:
        launcher.write_bytes(archive.read(LAUNCHER))
    commands = ["set autobond false"]
    inventory = {}
    for name, atoms, bonds in cases:
        if name in inventory:
            raise ValueError("Duplicate case " + name)
        inventory[name] = (len(atoms), len(bonds), sum(atom[1] for atom in atoms))
        (directory / f"{name}.mol").write_text(molfile(name, atoms, bonds))
        commands.extend([f'load "{name}.mol"', "set cipRule6Full false", "calculate chirality",
                         f'print "RESULT {name} [" + {{atomno=1}}.chirality + "," + {{atomno=2}}.chirality'
                         ' + "] " + {*}.count + " " + {*}.bonds.size + " " + {*}.formalCharge.sum'])
    script = directory / "reference.spt"
    script.write_text("\n".join([*commands, 'print "COMPLETE"', ""]))
    run = subprocess.run(["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jar),
                          str(launcher), "-nos", str(script)], cwd=directory, capture_output=True,
                         text=True, check=True, timeout=90)
    log = (run.stdout + run.stderr).splitlines()
    if log.count("COMPLETE") != 1 or any("script ERROR" in row for row in log):
        raise ValueError("Incomplete Jmol run")
    for row in log:
        if row.startswith("RESULT "):
            _, name, label, *counts = row.split()
            if inventory.pop(name) != tuple(map(int, counts)):
                raise ValueError("Atom, bond or charge mismatch in " + name)
            if label not in {"[e,e]", "[z,z]", "[E,E]", "[Z,Z]", "[,]"}:
                raise ValueError(row)
            print(row)
    if inventory:
        raise ValueError(f"Missing cases {list(inventory)}")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        replay(Path(sys.argv[1]), Path(directory))
