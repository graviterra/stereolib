"""Read sTDA stick spectra or calculate one gas-phase vertical spectrum from XYZ."""
import argparse
from dataclasses import asdict, dataclass
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


@dataclass(frozen=True)
class Transition:
    state: int
    energy_ev: float
    f_length: float
    f_velocity: float
    r_length: float
    r_velocity_corrected: float


def read_spectrum(path: Path) -> list[Transition]:
    """Read the six-column DATXY block written by sTDA 1.6.1."""
    lines = [s.strip() for s in path.read_text().splitlines()]
    if lines.count("DATXY") != 1:
        raise ValueError(f"{path}: expected one DATXY block")
    roots = []
    for line in lines[lines.index("DATXY") + 1:]:
        if not line:
            continue
        fields = line.split()
        if len(fields) != 6:
            raise ValueError(f"{path}: invalid root row {line!r}")
        numbers = tuple(map(float, fields[1:]))
        transition = Transition(int(fields[0]), *numbers)
        if (transition.state != len(roots) + 1 or not all(map(math.isfinite, numbers))
                or min(transition.f_length, transition.f_velocity) < 0
                or transition.energy_ev <= 0
                or (roots and transition.energy_ev < roots[-1].energy_ev)):
            raise ValueError(f"{path}: invalid root {transition}")
        roots.append(transition)
    if not roots:
        raise ValueError(f"{path}: empty DATXY block")
    return roots


def first_bright(roots: list[Transition]) -> Transition | None:
    """Operational selection used in this study, with a length-form f threshold of 0.05."""
    return next((root for root in roots if root.f_length >= 0.05), None)


def calculate(xyz: Path, output: Path, xtb4stda: Path, stda: Path, parameters: Path):
    """Run both programs in an isolated work directory, retain the validated stick spectrum."""
    xtb4stda, stda, parameters = (p.resolve(strict=True) for p in (xtb4stda, stda, parameters))
    with tempfile.TemporaryDirectory(prefix="ring-ecd-") as tmp:
        work = Path(tmp)
        shutil.copyfile(xyz, work / "geom.xyz")
        (work / "par").symlink_to(parameters, target_is_directory=True)
        env = dict(os.environ, XTB4STDAHOME="./par", OMP_NUM_THREADS="1",
                   OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_STACKSIZE="64M")
        for cmd, marker in (([xtb4stda, "geom.xyz"], "SCC done."),
                            ([stda, "-xtb", "-e", "10"], "sTDA done.")):
            p = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
            if p.returncode or marker not in p.stdout:
                raise RuntimeError(f"{cmd[0].name} failed\n{p.stdout[-1500:]}\n{p.stderr[-1500:]}")
        spectrum = work / "tda.dat"
        read_spectrum(spectrum)
        shutil.copyfile(spectrum, output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(required=True, dest="action")
    summary = sub.add_parser("summary")
    summary.add_argument("spectra", nargs="+", type=Path)
    run = sub.add_parser("calculate")
    for name in ("xyz", "output", "xtb4stda", "stda", "parameters"):
        run.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    if args.action == "calculate":
        calculate(args.xyz, args.output, args.xtb4stda, args.stda, args.parameters)
        return
    for path in args.spectra:
        roots = read_spectrum(path)
        bright = first_bright(roots)
        print(json.dumps({"path": str(path), "roots": len(roots), "first": asdict(roots[0]),
                          "first_bright": asdict(bright) if bright else None}))


if __name__ == "__main__":
    main()
