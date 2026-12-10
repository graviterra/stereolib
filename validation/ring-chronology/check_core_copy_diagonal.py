"""Compare the focus-bond expansion in open and cyclic single-donor alkene pairs."""

import argparse
import subprocess
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path
from zipfile import ZipFile

from check_branched_priority_invariance import stock_labels
from check_branched_reference_geometry import BINARY, LAUNCHER, SOURCES, coordinates
from check_two_ring_alkene_hands import (
    CCW,
    CW,
    DOUBLE,
    SINGLE,
    ST,
    observed,
    read,
    stock_row,
)
from rdkit import Chem, rdBase


def molecule(p, q, bridge, mirror=False, cis=True, *, tail=1):
    if min(p, q, bridge) < 0 or tail < 1:
        raise ValueError(
            "Expected nonnegative spacer lengths and a positive terminal alkyl length"
        )
    graph = Chem.RWMol()

    def append(parent, z=6, bond=SINGLE):
        child = graph.AddAtom(Chem.Atom(z))
        graph.AddBond(parent, child, bond)
        return child

    partner = graph.AddAtom(Chem.Atom(6))
    chlorine = append(partner, 17)
    append(partner, 9)
    root = append(partner, bond=DOUBLE)
    rays = []
    oxygens = []
    for side in range(2):
        tip = root
        arm = []
        for _ in range(p + 1):
            tip = append(tip)
            arm.append(tip)
        donor = tip
        rays.append(arm[0])
        for _ in range(q + 1):
            tip = append(tip)
        for _ in range(2):
            end = tip
            for _ in range(tail):
                end = append(end)
        hetero = append(donor, 8 if bridge else 9)
        if bridge:
            oxygens.append(hetero)
        # At D the entered neighbour order is [inward,outward,hetero,H].
        graph.GetAtomWithIdx(donor).SetChiralTag(CCW if bool(side) != mirror else CW)
    if bridge:
        tip = oxygens[0]
        for _ in range(bridge):
            tip = append(tip)
        graph.AddBond(tip, oxygens[1], SINGLE)
    axis = graph.GetBondBetweenAtoms(partner, root)
    axis.SetStereoAtoms(chlorine, rays[0])
    axis.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    Chem.SanitizeMol(graph)
    assert tuple(map(len, graph.GetRingInfo().AtomRings())) == (
        (2 * p + bridge + 5,) if bridge else ()
    )
    return graph.GetMol(), (partner, root), tuple(rays)


def prediction(p, q, mirror, cis, full):
    # First unmatched carbon branches into two methyls or opens the focus bond.
    # Full [C,C,C] > [C,C,H] > suppressed [C,C,0] > [C,H,H].
    inward = p < q or (p == q and full)
    left_R = inward != mirror
    return left_R, "z" if left_R == cis else "e"


def jmol_measure(folder, probes, jar, sources):
    for path, digest in ((jar, BINARY), (sources, SOURCES)):
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected Jmol jar {path}")
    launcher = folder / LAUNCHER
    launcher.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(sources) as archive:
        launcher.write_bytes(archive.read(LAUNCHER))
    script = folder / "measure.spt"
    commands = []
    for key, mol, ends, cis in probes:
        path = folder / f"{key}.mol"
        coordinates(mol, ends, cis, path)
        commands += [
            f'load "{path.name}"',
            "calculate chirality",
            f'print "FOCUS {key} " + {{atomno=1}}.chirality + " " + {{atomno=4}}.chirality + " " + {{atomno=4}}.cipRule',
        ]
    script.write_text("\n".join(commands) + "\n")
    run = subprocess.run(
        [
            "java",
            "-Xmx256m",
            "-Djava.awt.headless=true",
            "-cp",
            str(jar.resolve()),
            str(launcher.resolve()),
            "-nos",
            str(script.resolve()),
        ],
        check=True,
        cwd=folder,
        capture_output=True,
        text=True,
        timeout=180,
    )
    (folder / "jmol.log").write_text(run.stdout)
    rows = [
        line.split()[1:]
        for line in run.stdout.splitlines()
        if line.startswith("FOCUS ")
    ]
    assert len(rows) == len(probes) and {r[0] for r in rows} == {
        probe[0] for probe in probes
    }
    return {key: (left, right, rule) for key, left, right, rule in rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--classpath", required=True)
    parser.add_argument("--jmol", required=True, type=Path)
    parser.add_argument("--sources", required=True, type=Path)
    parser.add_argument(
        "--public",
        action="store_true",
        help="Check both expansion modes and consensus with the public reader.",
    )
    args = parser.parse_args()
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        raise ValueError("Use RDKit 2025.09.6 with assertions enabled")
    args.output.mkdir(parents=True, exist_ok=True)
    frames = StringIO()
    probes = []
    rows = {}
    for p, q, bridge, mirror, cis in product(
        range(4), range(4), (0, 1, 3), (False, True), (True, False)
    ):
        mol, ends, _ = molecule(p, q, bridge, mirror, cis)
        axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
        key = f"p{p}-q{q}-b{bridge}-m{int(mirror)}-c{int(cis)}"
        full, suppressed = (
            prediction(p, q, mirror, cis, mode)[1] for mode in (True, False)
        )
        rdkit = observed(mol, axis)
        stock_row(frames, key, mol, ends, suppressed)
        if args.public:
            for mode, expected in (
                ("full", full),
                ("suppressed", suppressed),
                ("consensus", full if full == suppressed else None),
            ):
                result = read(mol, bond_index=axis, core_copies=mode)
                end = next(e for e in result.ends if e.atom == ends[1])
                assert (
                    result.descriptor
                    == {"z": "seqCis", "e": "seqTrans", None: None}[expected]
                ), (key, mode, result)
                if expected is not None:
                    assert (end.rule, end.sphere) == ("5", p + 1), (key, mode, end)
        if (p, q) in ((0, 0), (1, 0), (0, 1), (1, 1), (2, 2)) and bridge in (0, 1):
            probes.append((key, mol, ends, cis))
        rows[key] = (full, suppressed, rdkit)
    stock = stock_labels(frames.getvalue(), args.classpath)
    assert stock.keys() == rows.keys()
    replay = []
    for frame in frames.getvalue().splitlines():
        fields = frame.split("\t")
        fields[6] = stock[fields[0]]
        replay.append("\t".join(fields))
    (args.output / "stock.tsv").write_text("\n".join(replay) + "\n")
    jmol = jmol_measure(args.output, probes, args.jmol, args.sources)
    with (args.output / "comparison.tsv").open("w") as stream:
        print(
            "case",
            "full",
            "suppressed",
            "RDKit",
            "Centres",
            "Jmol-partner",
            "Jmol-root",
            "Jmol-rule",
            sep="\t",
            file=stream,
        )
        for key, values in rows.items():
            full, suppressed, rdkit = values
            assert rdkit == stock[key] == suppressed, (key, values, stock[key])
            if key in jmol:
                assert jmol[key] == (suppressed, suppressed, "5"), (key, jmol[key])
            print(
                key,
                *values,
                stock[key],
                *jmol.get(key, ("-", "-", "-")),
                sep="\t",
                file=stream,
            )
    print(f"{len(rows)} molecular frames and {len(jmol)} coordinate readings.")


if __name__ == "__main__":
    main()
