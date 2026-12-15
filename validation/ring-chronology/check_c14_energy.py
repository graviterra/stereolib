#!/usr/bin/env python3
"""Probe the exact C14H28 witness with two empirical force fields.

From the repository root use OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
.cache/rooted-path-rdkit/bin/python -B validation/ring-chronology/check_c14_energy.py
(as one command). Compare energy differences within each field. To
measure disagreement, rescore identical points and fit one additive offset.
Curvatures are Cartesian, not vibrational frequencies. A finite search and
a numerical Hessian establish neither global optimality nor experimental
stability. No Lean builds, downloaded coordinates or external solvers.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import platform
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import Any

import numpy as np
from rdkit import Chem, rdBase
from rdkit.Chem import AllChem
from rdkit.ForceField.rdForceField import ForceField

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "output/six-vertex-manuscript/universal-geometry/geometry/cyclotetradecane.json"
FIELDS = ("MMFF94", "UFF")
SEEDS = {"ETKDGv3": 7311234, "random_DG": 3197844}
FIT_CUTOFF = 0.05
STEPS = (1e-3, 1e-4, 1e-5, 1e-6)
TOL = {"maxIts": 3000, "forceTol": 1e-8, "energyTol": 1e-12}
PERMS = np.array([(i + s * np.arange(14)) % 14 for i in range(14) for s in (1, -1)])
Array = np.ndarray
Record = dict[str, Any]
Embeddings = dict[str, dict[int, Array]]


def read_witness(raw: bytes) -> tuple[Chem.Mol, Array, list[str]]:
    data = json.loads(raw)
    atoms = data["atoms"]
    labels = [a["label"] for a in atoms]
    if data["coordinate_unit"] != "pm / sqrt(3)" or len(set(labels)) != 42:
        raise ValueError("Unexpected units or labels")
    xyz = np.array([a["xyz"] for a in atoms])
    if xyz.shape != (42, 3) or not np.issubdtype(xyz.dtype, np.integer):
        raise ValueError("Expected 42 integer triples")
    mol = Chem.RWMol()
    for atom in atoms:
        mol.AddAtom(Chem.Atom(atom["element"]))
    for a, b in data["single_bonds"]:
        mol.AddBond(labels.index(a), labels.index(b), Chem.BondType.SINGLE)
    m = mol.GetMol()
    Chem.SanitizeMol(m)
    for i, atom in enumerate(m.GetAtoms()):
        actual = {j.GetIdx() for j in atom.GetNeighbors()}
        expected = (
            {(i - 1) % 14, (i + 1) % 14, 14 + 2 * i, 15 + 2 * i} if i < 14 else {(i - 14) // 2}
        )
        if actual != expected or atom.GetAtomicNum() != (6 if i < 14 else 1):
            raise ValueError(f"Unexpected C14H28 graph or atom order at {labels[i]}")
    inv = np.r_[np.roll(np.arange(14), 7), np.roll(np.arange(14, 42), 14)]
    if np.any(xyz + xyz[inv] != xyz[0] + xyz[7]):
        raise ValueError("Expected exact inversion pairs")
    x = xyz / (100 * math.sqrt(3))
    m.AddConformer(Chem.Conformer(42))
    return m, x - x.mean(axis=0), labels


def field(m: Chem.Mol, name: str, x: Array) -> ForceField:
    """Fresh unconstrained field, including distant nonbonded interactions."""
    m.GetConformer().SetPositions(x)
    if name == "UFF":
        ff = AllChem.UFFGetMoleculeForceField(m, vdwThresh=100.0)
    else:
        params = AllChem.MMFFGetMoleculeProperties(m, mmffVariant=name)
        ff = AllChem.MMFFGetMoleculeForceField(m, params, nonBondedThresh=100.0)
    ff.Initialize()
    return ff


def fg(ff: ForceField, x: Array) -> tuple[float, Array]:
    p = x.ravel().tolist()
    # Evaluate energy first to refresh pair distances at the same coordinates.
    return ff.CalcEnergy(p), np.array(ff.CalcGrad(p))


def internal_frame(x: Array) -> Array:
    """Complement of the 3 translations and 3 rotations, no symmetry constraints."""
    y = x - x.mean(axis=0)
    axes = np.eye(3)
    rigid = np.column_stack(
        [np.tile(d, len(x)) for d in axes] + [np.cross(y, d).ravel() for d in axes]
    )
    if np.linalg.matrix_rank(rigid) != 6:
        raise ValueError("Expected a nonlinear molecule")
    return np.linalg.qr(rigid, mode="complete")[0][:, 6:]


def hessian(ff: ForceField, x: Array, h: float) -> tuple[Array, float]:
    z = x.ravel()
    raw = np.array([(fg(ff, z + d)[1] - fg(ff, z - d)[1]) / (2 * h) for d in h * np.eye(z.size)]).T
    return (raw + raw.T) / 2, float(np.linalg.norm(raw - raw.T) / np.linalg.norm(raw))


@dataclass
class Result:
    x: Array
    energy: float
    grad_norm: float
    status: int

    @property
    def converged(self) -> bool:
        return self.status == 0 and self.grad_norm < 1e-3 and math.isfinite(self.energy)


def relax(m: Chem.Mol, name: str, x: Array) -> Result:
    ff = field(m, name, x)
    for _ in range(3):
        status = ff.Minimize(**TOL)
        y = m.GetConformer().GetPositions()
        energy, g = fg(ff, y)
        result = Result(y, energy, float(np.linalg.norm(g)), status)
        if result.converged:
            break
    return result


def polish(ff: ForceField, result: Result) -> Array:
    """Tighten RDKit's gradient residual without fixing any internal coordinate."""
    if not result.converged:
        raise ArithmeticError("Requested stationary point did not converge")
    x = result.x
    for _ in range(3):
        energy, grad = fg(ff, x)
        if np.linalg.norm(grad) < 1e-8:
            return x
        b = internal_frame(x)
        h, _ = hessian(ff, x, 1e-5)
        step = b @ np.linalg.solve(b.T @ h @ b, b.T @ grad)
        trial = x - step.reshape(x.shape)
        e, g = fg(ff, trial)
        if (
            np.linalg.norm(step) > 1e-3
            or e > energy + 1e-9
            or np.linalg.norm(g) >= np.linalg.norm(grad)
        ):
            raise ArithmeticError("Newton refinement too large or failed to improve")
        x = trial
    if np.linalg.norm(fg(ff, x)[1]) >= 1e-8:
        raise ArithmeticError("Gradient did not reach tolerance")
    return x


def carbon_rmsd(x: Array, ref: Array) -> float:
    """Proper-rotation Kabsch fit over the 28 automorphisms of the carbon cycle."""
    a = x[:14] - x[:14].mean(axis=0)
    b = ref[:14] - ref[:14].mean(axis=0)
    u, _, v = np.linalg.svd(a[PERMS].transpose(0, 2, 1) @ b)
    u[:, :, 2] *= np.linalg.det(u @ v)[:, None]
    errors = a[PERMS] @ (u @ v) - b
    return float(np.sqrt(np.sum(errors**2, axis=(1, 2)).min() / 14))


def inversion(x: Array) -> float:
    """Max pair-sum residual about centroid, allowing H exchanges on each parent."""
    y = x - x.mean(axis=0)
    c = y[:7] + y[7:14]
    h = y[14:].reshape(14, 2, 3)
    residuals = [np.linalg.norm(h[:7] + h[7:, ::k], axis=2).max(axis=1) for k in (1, -1)]
    return float(max(np.linalg.norm(c, axis=1).max(), np.minimum(*residuals).max()))


def stats(values: Array, target: float) -> Record:
    return {
        "range": [float(values.min()), float(values.max())],
        "mean": float(values.mean()),
        "rms_deviation": float(np.sqrt(np.mean((values - target) ** 2))),
        "max_abs_deviation": float(np.abs(values - target).max()),
    }


def geometry(x: Array, labels: list[str]) -> Record:
    d = np.linalg.norm(x[:, None, :] - x[None, :, :], axis=2)

    def closest(pairs: list[tuple[int, int]]) -> Record:
        a, b = min(pairs, key=lambda p: d[p])
        return {"distance": float(d[a, b]), "pair": [labels[a], labels[b]]}

    c = range(14)
    h = range(14, 42)
    angles: dict[str, list[float]] = {"CCC": [], "CCH": [], "HCH": []}
    for i in c:
        for a, b in combinations([(i - 1) % 14, (i + 1) % 14, 14 + 2 * i, 15 + 2 * i], 2):
            key = ("C" if a < 14 else "H") + "C" + ("C" if b < 14 else "H")
            cosine = (x[a] - x[i]) @ (x[b] - x[i]) / (d[a, i] * d[b, i])
            angles[key].append(math.degrees(math.acos(float(np.clip(cosine, -1, 1)))))
    return {
        "inversion": inversion(x),
        "mirror_carbon_rmsd": carbon_rmsd(x, -x),
        "CC": stats(np.array([d[i, (i + 1) % 14] for i in c]), 1.54),
        "CH": stats(np.array([d[(j - 14) // 2, j] for j in h]), 1.09),
        "angles": {
            k: stats(np.array(v), math.degrees(math.acos(-1 / 3))) for k, v in angles.items()
        },
        "min_contacts": {
            "CC": closest([(i, j) for i, j in combinations(c, 2) if j - i not in (1, 13)]),
            "CH": closest([(i, j) for i in c for j in h if (j - 14) // 2 != i]),
            "HH": closest(
                [(i, j) for i, j in combinations(h, 2) if (i - 14) // 2 != (j - 14) // 2]
            ),
        },
    }


def gradient_audit(ff: ForceField, x: Array) -> Record:
    e, g = fg(ff, x)
    z = x.ravel()
    h = 1e-5
    fd = np.array(
        [
            (ff.CalcEnergy((z + d).tolist()) - ff.CalcEnergy((z - d).tolist())) / (2 * h)
            for d in h * np.eye(z.size)
        ]
    )
    return {
        "energy": e,
        "rms_gradient": float(np.sqrt(np.mean(g * g))),
        "max_gradient": float(abs(g).max()),
        "l2_gradient": float(np.linalg.norm(g)),
        "central_energy_difference_max_error": float(abs(g - fd).max()),
    }


def curvature(ff: ForceField, x: Array) -> tuple[Record, Array]:
    b = internal_frame(x)
    runs = []
    for h in STEPS:
        matrix, skew = hessian(ff, x, h)
        eig, modes = np.linalg.eigh(b.T @ matrix @ b)
        runs.append(
            {
                "step": h,
                "skew_ratio": skew,
                "lowest": eig[:6].tolist(),
                "largest": float(eig[-1]),
                "nonpositive": int((eig <= 0).sum()),
                "raw_six_nearest_zero": sorted(np.linalg.eigvalsh(matrix).tolist(), key=abs)[:6],
            }
        )
    # Check actual energy on both sides of every mode independently of the gradient.
    ref = fg(ff, x)[0]
    delta = 1e-3
    directions = (b @ modes).T.reshape(-1, *x.shape)
    increments = np.array(
        [
            [ff.CalcEnergy((x + s * delta * v).ravel().tolist()) - ref for s in (-1, 1)]
            for v in directions
        ]
    )
    fd = increments.sum(axis=1) / delta**2
    return {
        "internal_dof": len(eig),
        "hessians": runs,
        "finest_step_spectrum": eig.tolist(),
        "mode_energy_step": delta,
        "least_energy_increase": float(increments.min()),
        "max_abs_mode_curvature_error": float(np.max(abs(fd - eig))),
    }, directions


def stationary(
    m: Chem.Mol, name: str, result: Result, labels: list[str]
) -> tuple[Array, Record, Array]:
    ff = field(m, name, result.x)
    x = polish(ff, result)
    report = gradient_audit(ff, x)
    audit, modes = curvature(ff, x)
    report.update(
        {
            "geometry": geometry(x, labels),
            "curvature": audit,
            "before_polish_l2_gradient": result.grad_norm,
            "polish_step_norm": float(np.linalg.norm(x - result.x)),
            "xyz": x.tolist(),
        }
    )
    return x, report, modes


def perturbations(m: Chem.Mol, name: str, ref: Array, modes: Array, initial: Array) -> list[Record]:
    # For the exported atom order inversion acts by exchanging the two halves.
    inv = np.r_[np.roll(np.arange(14), 7), np.roll(np.arange(14, 42), 14)]
    trials = []
    rng = np.random.default_rng(12345)
    for origin, x, directions in [
        ("relaxed", ref, modes[:3]),
        ("initial", initial, rng.normal(size=(3, 42, 3))),
    ]:
        for i, direction in enumerate(directions):
            u = direction / np.linalg.norm(direction)
            if u.ravel()[np.argmax(abs(u))] < 0:
                u = -u
            parity = float(np.sum(-u[inv] * u))
            for scale in (-0.5, -0.1, 0.1, 0.5):
                start = x + scale * u
                z = relax(m, name, start)
                trials.append(
                    {
                        "origin": origin,
                        "direction": i,
                        "inversion_overlap": parity,
                        "scale": scale,
                        "converged": z.converged,
                        "energy": z.energy,
                        "gradient": z.grad_norm,
                        "status": z.status,
                        "rmsd": carbon_rmsd(z.x, ref),
                    }
                )
    return trials


def starts(m: Chem.Mol, count: int) -> Embeddings:
    """Preserve the embedding method and RDKit ID before any minimization."""
    out = {}
    for kind, seed in SEEDS.items():
        em = Chem.Mol(m)
        em.RemoveAllConformers()
        opts = AllChem.ETKDGv3()
        opts.randomSeed = seed
        opts.numThreads = 1
        opts.pruneRmsThresh = -1
        if kind == "random_DG":
            opts.useRandomCoords = True
            opts.useMacrocycleTorsions = False
            opts.useMacrocycle14config = False
            opts.useExpTorsionAnglePrefs = False
            opts.useBasicKnowledge = False
        ids = AllChem.EmbedMultipleConfs(em, numConfs=count, params=opts)
        out[kind] = {i: em.GetConformer(i).GetPositions() for i in ids}
    return out


@dataclass
class Candidate:
    source: str
    conformer_id: int
    result: Result
    rmsd: float


def matching_starts(alternatives: list[Candidate], competitor: Array) -> list[Record]:
    """List every close carbon fit to either orientation before polishing."""
    matches = []
    for c in alternatives:
        direct = carbon_rmsd(c.result.x, competitor)
        mirror = carbon_rmsd(c.result.x, -competitor)
        if min(direct, mirror) <= FIT_CUTOFF:
            matches.append(
                {
                    "source": c.source,
                    "conformer_id": c.conformer_id,
                    "energy": c.result.energy,
                    "rmsd_to_competitor": direct,
                    "rmsd_to_mirrored_competitor": mirror,
                }
            )
    return matches


def search(
    m: Chem.Mol, name: str, ref: Array, e0: float, inputs: Embeddings
) -> tuple[Record, Result]:
    summary: Record = {}
    alternatives = []
    for kind, points in inputs.items():
        good = []
        for identifier, x in points.items():
            r = relax(m, name, x)
            if r.converged:
                good.append(Candidate(kind, identifier, r, carbon_rmsd(r.x, ref)))
        alternatives.extend(c for c in good if c.rmsd > FIT_CUTOFF)
        energies = [c.result.energy for c in good]
        summary[kind] = {
            "embedded": len(points),
            "converged": len(good),
            "within_0.05_A": sum(c.rmsd <= FIT_CUTOFF for c in good),
            "lower_by_1e-5": sum(e < e0 - 1e-5 for e in energies),
            "energy_range": [min(energies), max(energies)] if good else None,
        }
    if not alternatives:
        raise ArithmeticError("No distinct converged conformer found")
    best = min(alternatives, key=lambda c: c.result.energy)
    summary["best_distinct"] = {
        "source": best.source,
        "conformer_id": best.conformer_id,
        "rmsd": best.rmsd,
    }
    summary["nearest_distinct_rmsd"] = min(c.rmsd for c in alternatives)
    summary["competitor_fits"] = matching_starts(alternatives, best.result.x)
    return summary, best.result


def best_offset(differences: dict[str, float]) -> Record:
    """The midpoint minimizes the largest residual on these fixed inputs."""
    low = min(differences, key=differences.__getitem__)
    high = max(differences, key=differences.__getitem__)
    a, b = differences[low], differences[high]
    return {
        "lowest_UFF_minus_MMFF94": low,
        "highest_UFF_minus_MMFF94": high,
        "offset_added_to_MMFF94": (a + b) / 2,
        "minimum_max_abs_disagreement": (b - a) / 2,
    }


def fixed_geometry_audit(m: Chem.Mol, report: Record) -> Record:
    """Compare fields at the very same 42-atom inputs, without relaxation."""
    results: Record = {}
    combined = {}
    for origin in FIELDS:
        scores: Record = {}
        for name in FIELDS:
            pair = {}
            for key in ("relaxed", "competitor"):
                x = np.array(report[origin][key]["xyz"])
                pair[key] = fg(field(m, name, x), x)[0]
                if name == origin and abs(pair[key] - report[origin][key]["energy"]) > 1e-9:
                    raise ArithmeticError(f"Rescoring changed the {name} {key} energy")
            pair["competitor_minus_relaxed"] = pair["competitor"] - pair["relaxed"]
            scores[name] = pair
        gaps = {
            f"{origin}.{key}.xyz": scores["UFF"][key] - scores["MMFF94"][key]
            for key in ("relaxed", "competitor")
        }
        combined.update(gaps)
        results[origin] = {"scores": scores, "offset_fit": best_offset(gaps)}
    results["all_four"] = best_offset(combined)
    return results


def run(source: Path, count: int) -> Record:
    raw = source.read_bytes()
    m, initial, labels = read_witness(raw)
    inputs = starts(m, count)
    out: Record = {
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "labels": labels,
        "versions": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "rdkit": rdBase.rdkitVersion,
        },
        "units": {
            "energy": "kcal/mol",
            "distance": "angstrom",
            "angles": "degrees",
            "gradient": "kcal/mol/angstrom",
            "curvature": "kcal/mol/angstrom^2",
        },
        "protocol": {
            "minimize": TOL,
            "max_minimization_calls": 3,
            "converged_L2_below": 1e-3,
            "polished_L2_below": 1e-8,
            "nonbonded_threshold": 100.0,
            "starts_each": count,
            "seeds": SEEDS,
            "reference_lengths": {"CC": 1.54, "CH": 1.09},
            "reference_angle": math.degrees(math.acos(-1 / 3)),
            "inversion": "Maximum pair-sum norm about the centroid, opposite carbons and best local H exchange",
            "rmsd": "Carbon RMSD minimized over translations, proper rotations and all 28 cycle automorphisms",
            "mirror_carbon_rmsd": "Carbon RMSD to the coordinatewise negative of the same geometry. Nonzero residual concerns the static carbon frame only.",
            "projector": "Cartesian orthogonal complement to 3 translations and 3 infinitesimal rotations",
            "gradient_check_step": 1e-5,
            "perturbation_scale": "L2 displacement in angstroms, 3 softest modes at relaxed reference or 3 Gaussian perturbations at input (seed 12345)",
            "inversion_overlap": "dot(u, -u[opposite]) on the exported atom order, -1 breaks inversion",
            "embedding": "ETKDGv3, or random-coordinate distance geometry with torsion preferences, basic knowledge and macrocycle terms disabled. No RMSD pruning.",
            "selection": "Lowest converged energy with carbon RMSD above 0.05 A from relaxed input. Each ID is the original RDKit conformer ID for its embedding method, before minimization.",
            "competitor_fits": "Among distinct converged starts, carbon RMSD at most 0.05 angstrom to the competitor or its inversion. Fits use unpolished minimized coordinates on both sides.",
            "fixed_geometry": "Outer key identifies the optimizing field. Scores are single-point energies of its archived relaxed.xyz and competitor.xyz in labels order. No coordinates change between scoring fields.",
            "offset_fit": "Minimize max |UFF(x) - (MMFF94(x) + c)| over one constant c, in kcal/mol. The midpoint of the range of differences attains half its width, separately for each fixed pair and for all four points together.",
        },
        "scope": "Finite numerical search. Comparisons use within-field differences or a fitted offset. Disagreement between models does not measure error relative to experiment. No global, kinetic or experimental claim.",
        "initial_geometry": geometry(initial, labels),
    }
    best = {}
    for name in FIELDS:
        init = gradient_audit(field(m, name, initial), initial)
        ref, relaxed, modes = stationary(m, name, relax(m, name, initial), labels)
        trials = perturbations(m, name, ref, modes, initial)
        independent, result = search(m, name, ref, relaxed["energy"], inputs)
        alt, competitor, _ = stationary(m, name, result, labels)
        best[name] = alt
        out[name] = {
            "initial": init,
            "relaxed": relaxed,
            "carbon_rmsd_from_input": carbon_rmsd(ref, initial),
            "perturbations": trials,
            "independent": independent,
            "competitor": competitor,
            "competitor_minus_reference": competitor["energy"] - relaxed["energy"],
        }
    out["fixed_geometry"] = fixed_geometry_audit(m, out)
    for a, b in [FIELDS, FIELDS[::-1]]:
        z = relax(m, b, best[a])
        out[a]["competitor_relaxed_in_other_field"] = {
            "target": b,
            "status": z.status,
            "energy": z.energy,
            "gradient": z.grad_norm,
            "rmsd_to_target_competitor": carbon_rmsd(z.x, best[b]),
        }
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--starts", type=int, default=128, help="Number per embedding method")
    parser.add_argument("--out", type=Path, default=ROOT / "tmp/universal/c14-energy.json")
    args = parser.parse_args()
    if args.starts <= 0:
        parser.error("--starts must be positive")
    report = run(args.source, args.starts)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    for ff in FIELDS:
        print(
            ff,
            "initial, relaxed, competitor (kcal/mol)",
            *(round(report[ff][k]["energy"], 8) for k in ("initial", "relaxed", "competitor")),
        )


if __name__ == "__main__":
    main()
