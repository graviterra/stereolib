"""Check the published neutron replay, vector identity and cone tests."""

import sys
from itertools import combinations, product
from math import cos, dist, isclose, radians, sin
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from ring_neutron import (
    CELL,
    TABLE,
    cone,
    coordinates,
    optimize,
    printed_box,
    replay,
    threshold,
)


def close(x: float, y: float, tol: float = 1e-10) -> None:
    if not isclose(x, y, rel_tol=0, abs_tol=tol):
        raise AssertionError((x, y, tol))


def verify_cell() -> None:
    """Cross-check all 15 distances against the independent direct metric."""
    a, b, c, alpha, beta, gamma = CELL
    p = coordinates()
    for i, j in combinations(TABLE, 2):
        x, y, z = (
            length * (ti - tj) / 1e4
            for length, ti, tj in zip((a, b, c), TABLE[i], TABLE[j], strict=True)
        )
        square = (
            x * x
            + y * y
            + z * z
            + 2
            * (
                x * y * cos(radians(gamma))
                + y * z * cos(radians(alpha))
                + z * x * cos(radians(beta))
            )
        )
        close(dist(p[i], p[j]) ** 2, square)


def verify_record() -> None:
    p = coordinates()
    data = replay(p)
    close(data["length_C1_C2"], 1.340742958482)
    close(data["torsions"]["C8_C3"], 138.050631705057)
    close(data["torsions"]["H1_H2"], -177.249349935426)
    close(data["torsions"]["C8_H2"], -17.584327094290)
    close(data["torsions"]["H1_C3"], -21.614391136079)
    close(data["mixed_mean"], -19.599359115185)
    left, right = map(abs, data["signed_local_turns"])
    close(left, 20.334977158864)
    close(right, 24.365041200653)
    close(data["mixed_mean"], data["E_mean_turn"])
    close(data["mixed_mean"], -data["magnitude_via_decomposition"])
    close(data["E_sum_dot"], -data["Z_sum_dot"])
    close(
        data["E_sum_dot"],
        4
        * cos(radians(left / 2))
        * cos(radians(right / 2))
        * cos(radians(data["mixed_mean"])),
    )
    # Compare with the separately rounded neutron angle table and discussion
    # in Ermer & Mason (1982), Fig. 3b. Tolerances reflect their quoted s.u.s.
    for x, y, t in (
        (left, 20.4, 0.4),
        (right, 24.3, 0.3),
        (data["mixed_mean"], -19.6, 0.3),
        (data["torsions"]["C8_C3"], 138.1, 0.1),
    ):
        close(x, y, t)
    close(data["E_actual"]["margin_squared"], 0.871867919617)
    close(data["E_actual"]["radius"], data["delta"] / 2)
    if data["Z_actual"] is not None:
        raise AssertionError("unexpected Z support")
    # Inversion reverses the signed twist while preserving the E decision.
    rev = replay({k: (-x, -y, -z) for k, (x, y, z) in p.items()})
    close(rev["mixed_mean"], -data["mixed_mean"])
    close(rev["E_mean_turn"], -data["E_mean_turn"])
    close(rev["E_sum_dot"], data["E_sum_dot"])
    close(rev["E_actual"]["margin_squared"], data["E_actual"]["margin_squared"])
    close(rev["E_actual"]["center"], -data["E_actual"]["center"])
    if rev["Z_actual"] is not None:
        raise AssertionError("inversion changed Z support")
    verify_chord(data)


def verify_chord(data: dict) -> None:
    chord = data["chord"]
    z = chord["squared_lengths"]["z"]
    close(chord["cos_delta"], cos(radians(data["delta"])))
    close(chord["cos_delta"], (z - chord["center"]) / chord["half_width"])
    if not chord["unequal_threshold"] < z < chord["equalized_threshold"]:
        raise AssertionError("lost the chord separation")
    limit = data["equal_limit"]
    close(threshold(chord, limit, limit), z)
    for left, right in product(range(45), repeat=2):
        direct = cone(data["delta"], left, right)["strict_45"]
        if direct != (threshold(chord, left, right) < z):
            raise AssertionError(("chord", left, right))


def verify_arcs() -> None:
    """Check exact-angle thresholds and a numerical extremal ray oracle."""
    if printed_box() != {
        "lower_angles": [41.8, 20.0, 24.0],
        "unequal_min_width": 85.8,
        "equalized_min_width": 89.8,
        "upper_angles": [42.0, 20.8, 24.6],
        "unequal_max_width": 87.4,
        "equalized_max_width": 91.2,
    }:
        raise AssertionError("changed printed-angle sensitivity")
    for delta, left, right in product(
        (0, 1, 12, 42, 45, 89), (0, 1, 20, 24, 44), (0, 2, 23, 25, 44)
    ):
        r = cone(delta, left, right)
        close(2 * r["radius"], max(2 * left, 2 * right, delta + left + right))
        if r["strict_45"] != (delta + left + right < 90):
            raise AssertionError(("angle test", delta, left, right))
        rays = tuple(
            (cos(radians(t)), sin(radians(t)), 0.0)
            for t in (0, -delta, left, -left, -delta + right, -delta - right)
        )
        best = optimize((0.0, 0.0, 1.0), rays)
        if best is None:
            raise AssertionError("unexpected failure of positive support")
        close(best["radius"], r["radius"])
        close(best["center"], r["center"])
        close(best["margin_squared"], r["margin_squared"])


if __name__ == "__main__":
    verify_cell()
    verify_record()
    verify_arcs()
    print(
        "Neutron replay passed. 15 metric distances, both twist routes, inversion, 2025 chord tests and 150 covering arcs."
    )
