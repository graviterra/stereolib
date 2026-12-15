"""Replay selected Pascal-group cyclophane geometry from printed and archived data.

The 1999 determinant replay needs no downloads. With --sources, additionally
authenticate the source files and evaluate the 2005, 2010 and 2018 records.
See docs/papers/ring-motion-manuscript/pascal-bridges.md for registration.
"""

import argparse
import hashlib
import json
import math
import re
import subprocess
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

# Chen et al., 10.1021/ja993503h, SI Table 2, S9, S10, S41.
# Fractional coordinates x 10000, central values only. Order: P(1),
# C(11), C(20), C(29), then basal C(1) through C(6). The two split
# models share P(1'), C(11'), C(20'). Keep their 29 and basal sets together.
ROWS = {
    "1": [
        (4288, 861, 928),
        (4140, -1041, 745),
        (3830, 1034, 1223),
        (3644, 1792, 295),
        (6641, 498, 1789),
        (6652, 902, 2209),
        (6418, 2238, 2231),
        (6204, 3219, 1833),
        (6202, 2874, 1421),
        (6410, 1478, 1402),
    ],
    "1-prime": [
        (694, -1315, -787),
        (825, 569, -575),
        (1279, -1484, -978),
        (1291, -2314, -150),
        (-1712, -1059, -2382),
        (-1429, -1836, -2588),
        (-1119, -3197, -2396),
        (-1081, -3748, -1986),
        (-1306, -3091, -1745),
        (-1672, -1669, -1969),
    ],
    "1-double-prime": [
        (694, -1315, -787),
        (825, 569, -575),
        (1279, -1484, -978),
        (1183, -2171, -137),
        (-1518, -1415, -2405),
        (-1218, -2280, -2560),
        (-1053, -3690, -2442),
        (-1208, -4227, -2105),
        (-1546, -3347, -1953),
        (-1661, -2018, -2087),
    ],
    "4": [
        (8131, 1581, 5388),
        (7367, 1335, 4357),
        (10131, 1531, 5667),
        (8120, 2585, 5931),
        (11837, 3907, 3985),
        (12341, 3245, 3735),
        (13452, 3094, 4213),
        (14056, 3635, 4947),
        (13587, 4305, 5212),
        (12474, 4434, 4726),
    ],
}
S4 = (6828, 838, 5751)
SOURCES = {
    "5767434.pdf": "35d631ebd440cc3f96ad1a4ddfc5c14a4b52bd25490b35b5ae222d5df280bfc3",
    "5767437.pdf": "12be889fd4d94b611181b939df5d42684c81c7253abc27e4817c5ea170b7b462",
    "song.cif": "83ed722fed7bc1af863d51f5dbe6313659edae1831bd924c379441c7d5329ef6",
    "4481227.cif": "fbc2233f9605d2e1b793917c6aa560a88fbe9df9d838643930236714eecef3fe",
    "4481215.cif": "0a745c360cfd1484db6b8dd94d2b35a5a765fd8d71ba99c4414189cc85170377",
    "methyl.pdf": "7022e6867205446fd0c90693cd70d02e6433c343b7f1c49d0e83f3a137b7fd58",
}


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def volume(a, b, c, x):
    u, v, w = sub(b, a), sub(c, a), sub(x, a)
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        + u[1] * (v[2] * w[0] - v[0] * w[2])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    )


def ratio(p, a, b, c, *deck):
    return Fraction(
        len(deck) * volume(a, b, c, p), sum(volume(a, b, c, x) for x in deck)
    )


def sign_box(points, r):
    # A determinant is affine in each of the twelve coordinates separately.
    corners = [
        [(x + i, y + j, z + k) for i, j, k in product((-r, r), repeat=3)]
        for x, y, z in points
    ]
    samples = [volume(*row) for row in product(*corners)]
    return min(samples), max(samples)


def chen():
    result = {}
    for tag, row in ROWS.items():
        p, a, b, c, *deck = row
        rho = ratio(*row)
        for tri in permutations((a, b, c)):
            assert ratio(p, *tri, *deck) == rho
        assert ratio(*[(-x, z, -y) for x, y, z in row]) == rho
        assert (rho > 0) == (tag != "4")
        others = [*deck, S4] if tag == "4" else deck
        boxes = [sign_box([a, b, c, x], 54) for x in (p, *others)]
        signs = [1 if low > 0 else -1 if high < 0 else 0 for low, high in boxes]
        assert 0 not in signs and len(set(signs[1:7])) == 1
        assert (signs[0] == signs[1]) == (rho > 0)
        if tag == "4":
            assert signs[-1] == signs[0]
        result[tag] = {
            "ratio": str(rho),
            "decimal": round(float(rho), 6),
            "box_signs_P_then_deck_then_S4_if_present": signs,
        }
    return result


def cif(path):
    # Only the hash-pinned records below, not a general CIF parser.
    raw = path.read_bytes()
    if path.name == "song.cif":  # MacBinary data fork
        raw = raw[128 : 128 + int.from_bytes(raw[83:87], "big")]
    tags, atoms = {}, {}
    for line in raw.decode("latin1").splitlines():
        fields = line.split()
        if len(fields) > 1 and fields[0].startswith("_cell_"):
            tags[fields[0]] = float(fields[1].split("(")[0])
        if (
            len(fields) > 5
            and fields[1] in ("C", "O")
            and re.fullmatch(r"[CO]\d+[AB]?", fields[0])
        ):
            atoms[fields[0]] = tuple(float(x.split("(")[0]) for x in fields[2:5])
    return tags, atoms


def song(folder):
    tags, atoms = cif(folder / "song.cif")
    c = tags["_cell_length_c"]
    results = {}
    for label in "AB":
        z1, z2, z6, z11, z12 = [atoms[f"C{i}{label}"][2] for i in (1, 2, 6, 11, 12)]
        base = (z1 + z2) / 2
        assert base < z12 < z11 < z6
        results[label] = {
            "methyl_to_centroid_A": round((z12 - base) * c, 4),
            "bond_A": round((z11 - z12) * c, 4),
            "bridgehead_ratio": round((z11 - z6) / (base - z6), 6),
        }
    assert [round(r["methyl_to_centroid_A"], 2) for r in results.values()] == [
        2.90,
        2.87,
    ]
    return results


def qin(folder, disulfone):
    tags, atoms = cif(folder / ("4481215.cif" if disulfone else "4481227.cif"))
    a, b, c = (tags["_cell_length_" + x] for x in "abc")
    assert tags["_cell_angle_alpha"] == tags["_cell_angle_gamma"] == 90
    beta = math.radians(tags["_cell_angle_beta"])

    def cartesian(v):
        x, y, z = v
        return a * x + c * z * math.cos(beta), b * y, c * z * math.sin(beta)

    if disulfone:
        half = [atoms[f"C{i}"] for i in (10, 11, 12)]
        ring = half + [(-x, y, 1.5 - z) for x, y, z in half]
    else:
        ring = [atoms[f"C{i}"] for i in range(17, 23)]
    g = cartesian(tuple(sum(column) / 6 for column in zip(*ring, strict=True)))
    carbon = cartesian(atoms["C8"])
    oxygen = cartesian(atoms["O3" if disulfone else "O1"])
    u, v = sub(oxygen, carbon), sub(g, carbon)
    cosine = sum(x * y for x, y in zip(u, v, strict=True)) / (
        math.hypot(*u) * math.hypot(*v)
    )
    angle = math.degrees(math.acos(max(-1, min(1, cosine))))
    row = [
        round(math.dist(carbon, oxygen), 3),
        round(math.dist(oxygen, g), 3),
        round(angle, 2),
    ]
    assert row == ([1.219, 2.909, 0.0] if disulfone else [1.215, 4.610, 87.99])
    return {"carbonyl_A": row[0], "O_centroid_A": row[1], "angle_deg": row[2]}


def xiao(folder):
    text = subprocess.check_output(
        ["pdftotext", "-layout", str((folder / "methyl.pdf").resolve()), "-"], text=True
    )
    records = {}
    for block in re.split(r"Compound 2\s+(?=\S+ optimized with C3 symmetry)", text)[1:]:
        name = block.split(" optimized", 1)[0]
        atoms = {}
        for line in block.splitlines():
            if re.fullmatch(r"\s*\d+\s+\d+\s+0(\s+-?\d+\.\d+){3}\s*", line):
                i, z, _, *xyz = line.split()
                atoms[int(i)] = int(z), tuple(round(float(x) * 1_000_000) for x in xyz)
        assert len(atoms) == 87
        assert [atoms[i][0] for i in (1, 2, 3, 4)] == [14, 1, 6, 6]
        coord = {i: p for i, (_, p) in atoms.items()}
        output = {}
        for center, other, side, neighbors in [
            (1, 4, 2, (54, 62, 72)),
            (4, 1, 3, (14, 22, 32)),
        ]:
            p, q, t = coord[center], coord[other], coord[side]
            assert p[:2] == q[:2] == t[:2] == (0, 0)
            assert 0 < (t[2] - p[2]) / (q[2] - p[2]) < 1
            assert all(atoms[i][0] == 6 for i in neighbors)
            rho = ratio(p, *(coord[i] for i in neighbors), q)
            assert 0 < rho < 1
            output[f"center_{center}_ratio"] = round(float(rho), 6)
        output["H_to_methyl_C_A"] = abs(coord[2][2] - coord[3][2]) / 1_000_000
        records[name] = output
    assert len(records) == 11
    return records


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("replay requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path)
    folder = parser.parse_args().sources
    report = {"Chen_1999": chen()}
    if folder:
        for name, expected in SOURCES.items():
            if hashlib.sha256((folder / name).read_bytes()).hexdigest() != expected:
                raise ValueError(f"unexpected source bytes in {name}")
        report.update(
            Song_2005=song(folder),
            Qin_2010_3=qin(folder, False),
            Qin_2010_4=qin(folder, True),
            Xiao_2018_calculated=xiao(folder),
        )
    print(json.dumps(report, indent=2, sort_keys=True))
