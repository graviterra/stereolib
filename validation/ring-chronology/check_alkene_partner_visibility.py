"""Trace a single donor's return to the alkene root with Jmol 14.29.17."""
import argparse
from itertools import product
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_core_copy_jmol import graphs, molfile
from check_figure14_regeneration import CIP, LAUNCHER, REPLAY, ROOT, compile_overlay, pinned


# The copied root has one duplicate of its parent. In the counted-once
# intervention replace that leaf with a real partner, omitting the reverse
# duplicate. In the retained intervention add the real partner at the vacant
# parent slot and allow normal reverse duplicate creation.
CHANGES = [
    ('    private void addReturnPath','''    private boolean omitPartnerDuplicate;
    private void addReturnPath'''),
    ('        int order = data.getBondOrder(bond);\n        if (order == 2)', '''        if (isParentBond && omitPartnerDuplicate) continue;
        int order = data.getBondOrder(bond);
        if (order == 2)'''),
    ('      path.addLast(null);\n      for', '''      path.addLast(null);
      CIPAtom restored = null;
      String mode = System.getProperty("partner.mode", "observe");
      for'''),
    ('        newSub.nPriorities = 0;', '''        if (oldParent == root && root.atomIndex == 0 && root.parent != null && atomIndex == 2) {
          for (int k = 0; k < newSub.atoms.length; k++) {
            CIPAtom tip = newSub.atoms[k];
            if (tip.atom != root.parent.atom || !tip.multipleBondDuplicate) continue;
            System.out.println("TIP " + tip.atomIndex + " " + tip.isDuplicate + " " + (tip.atoms[0] == null) + " " + (root.parent.atoms[0] == null));
            if (mode.equals("observe")) break;
            CIPAtom partner = new CIPAtom().create(tip.atom, newSub, true, false, false);
            partner.omitPartnerDuplicate = !mode.equals("retain");
            partner.setNode();
            if (mode.equals("mask-fluorine")) {
              for (CIPAtom child : partner.atoms)
                if (child.atom != null && child.elemNo == 9) child.elemNo = 6;
            }
            String[] children = new String[partner.atoms.length];
            for (int j = 0; j < children.length; j++) {
              CIPAtom child = partner.atoms[j];
              children[j] = child.atom == null ? "-" : child.atomIndex + ":" + (int) child.elemNo +
                  (child.isDuplicate ? ":D" : ":R");
            }
            Arrays.sort(children);
            System.out.println("PARTNER " + String.join(",", children));
            if (partner.omitPartnerDuplicate) newSub.atoms[k] = partner;
            else restored = partner;
            break;
          }
        }
        if (oldParent == null && restored != null) newSub = restored;
        newSub.nPriorities = 0;'''),
    ('            rs = data.checkHandedness(atom1);','''            rs = data.checkHandedness(atom1);
            if (root.atomIndex == 0 && root.parent != null && atomIndex == 2)
              System.out.println("DONOR " + parent.atomIndex + " " + ruleNames[rule] + " " +
                atom1.atoms[0].atomIndex + "," + atom1.atoms[1].atomIndex + "," +
                atom1.atoms[2].atomIndex + "," + atom1.atoms[3].atomIndex + " " + (rs == STEREO_R ? "R" : rs == STEREO_S ? "S" : "unknown"));'''),
    ('    int ruleB = currentRule;', '''    int ruleB = currentRule;
    if (atop >= 0 && btop >= 0) System.out.println("WIN " + a.getIndex() + " " + a1.atoms[atop].atomIndex + " " + ruleNames[ruleA] + " " + b.getIndex() + " " + b2.atoms[btop].atomIndex + " " + ruleNames[ruleB]);'''),
]


def swapped(atoms, i, j):
    result = list(atoms)
    result[i] = atoms[i][:2] + atoms[j][2:]
    result[j] = atoms[j][:2] + atoms[i][2:]
    return result


def inputs(directory, export):
    export = pinned(export,
                    "76723795bd9195f4d1eb9ce97434573f29fdaab8c900b4c7bdf964ea3d78bca7")
    calls = ["set autobond false"]
    cases = {}
    for name, atoms, bonds in graphs(export):
        if name.startswith("acyclic"):
            continue
        charged = name.startswith("cation")
        far = 14 if charged else 16
        for donor, face in product((False, True), repeat=2):
            key = f"{name}-donor{int(donor)}-face{int(face)}"
            points = swapped(atoms, 5, 7) if donor else atoms
            if face:
                points = swapped(points, far, far+1)
            cases[key] = (charged, "-F" in name, name.endswith("-mirror"), donor, face)
            (directory / f"{key}.mol").write_text(molfile(key, points, bonds))
            calls.extend([f'print "CASE {key}"', f'load "{key}.mol"', "set cipRule6Full false",
                          "calculate chirality", f'print "RESULT {key} [" + {{atomno=1}}.chirality'
                          ' + "," + {atomno=2}.chirality + "]"'])
    if len(cases) != 32:
        raise ValueError("Incomplete geometry panel")
    script = directory / "probe.spt"
    script.write_text("\n".join([*calls, 'print "COMPLETE"', ""]))
    return script, cases


def expected(key, settings, mode):
    charged, fluoro, mirror, donor, face = settings
    far = 14 if charged else 16
    # Existing kernel-checked full orders, and the terminal-only prediction.
    incoming = ((charged or fluoro) if mode == "retain" else
                (charged and fluoro and mode == "once"))
    left_r = (not incoming) ^ mirror ^ donor
    same_side = (left_r if charged else incoming ^ donor) ^ face
    label = ("z" if same_side else "e") if charged else ("Z" if same_side else "E")
    result = f"RESULT {key} [{label},{label}]"
    if mode == "stock":
        return [result]
    rows = []
    for parent, other, hand_r in [(5, 7, left_r), (7, 5, not left_r)]:
        first, second = (parent, 8) if incoming else (8, parent)
        rows.append("TIP 1 true true true")
        if mode != "observe":
            distal_z = 9 if fluoro and mode != "mask-fluorine" else 6
            children = [f"{far}:{distal_z}:R", f"{far+1}:1:R", "-"]
            children.append("0:6:D" if mode == "retain" else "-")
            rows.append("PARTNER " + ",".join(sorted(children)))
        rows.append(f"DONOR {parent} 1a {first},{second},{other},{far+2} {'R' if hand_r else 'S'}")
    near = 4 if same_side ^ face else 6
    return [*rows, f"WIN 0 {near} {'5' if charged else '4b'} 1 {far} 1a", result]


def run(directory, export):
    jar = pinned(REPLAY / "jmol.jar", "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07")
    src = pinned(REPLAY / "sources.jar", "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9")
    launcher = directory / LAUNCHER
    launcher.parent.mkdir(parents=True)
    with ZipFile(src) as archive:
        launcher.write_bytes(archive.read(LAUNCHER))
        code = archive.read(CIP).decode().replace("\r\n", "\n")
    for old, new in CHANGES:
        if code.count(old) != 1:
            raise ValueError(f"Missing or ambiguous insertion site: {old}")
        code = code.replace(old, new)
    overlay = directory / "overlay"
    compile_overlay(overlay, jar, code)
    script, cases = inputs(directory, export)
    for mode in ("stock", "observe", "once", "retain", "mask-fluorine"):
        cp = str(jar) if mode == "stock" else os.pathsep.join(map(str, (overlay, jar)))
        result = subprocess.run(["java", "-Xmx256m", "-Djava.awt.headless=true", f"-Dpartner.mode={mode}",
                                 "-cp", cp, str(launcher), "-nos", str(script)], cwd=directory,
                                capture_output=True, text=True, timeout=120, check=True)
        log = (result.stdout + result.stderr).splitlines()
        if log.count("COMPLETE") != 1 or any("Exception" in line or "script ERROR" in line for line in log):
            raise ValueError("Incomplete Jmol run in " + mode)
        actual = [l for l in log if l.startswith(("TIP ", "PARTNER ", "DONOR ", "WIN ", "RESULT ", "CASE "))]
        wanted = [row for key, case in cases.items() for row in [f"CASE {key}", *expected(key, case, mode)]]
        if actual != wanted:
            for i, (got, want) in enumerate(zip(actual, wanted)):
                if got != want:
                    raise ValueError(f"{mode}, row {i}: {got!r}, expected {want!r}")
            raise ValueError(f"{mode}: expected {len(wanted)} trace rows, got {len(actual)}")
        print(mode)
        print("\n".join(actual))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=Path, required=True,
                        help="SHA-pinned CoreCopyControl.lean coordinate export")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        run(Path(directory), args.cases)
