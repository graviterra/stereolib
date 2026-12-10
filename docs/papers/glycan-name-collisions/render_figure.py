"""Draw both seven-residue glycans after a stereochemical audit of the three structures.

Requires RDKit and Matplotlib. If they use separate Python environments, run
python3 render_figure.py --chem-python /path/to/python-with-rdkit.
SNFG symbols follow https://www.ncbi.nlm.nih.gov/glycans/snfg.html.
The reference alpha-D-glucopyranose is PubChem CID 79025.
"""

import argparse
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DATA = HERE.parent / "data/glycan-fragment-transfer"
CIDS = (91859405, 91858366)
DIFF = (4, 4, 6, 3)


def audit():
    sys.path.insert(0, str(ROOT / "validation/ring-chronology"))
    from check_glucan_external_records import (
        REFERENCE_SMILES,
        atomic,
        local,
        neigh,
        sugar_rings,
    )
    from rdkit import Chem
    from rdkit.Chem import rdCIPLabeler

    def record(stem):
        return json.loads((DATA / (stem + ".json")).read_text())

    refs = {r["CID"]: r for r in record("structures")}
    names = {r["CID"]: r["IUPACName"] for r in record("names")}
    parsed = record("parsed")
    a, b = CIDS
    assert names[a] == names[b] and len(names[a]) == 457
    assert parsed[str(a)] == parsed[str(b)]
    reference = Chem.MolFromSmiles(REFERENCE_SMILES)
    assert Chem.MolToInchiKey(reference) == "WQZGKKKJIJFFOK-DVKNGEFBSA-N"
    (base_ring,) = sugar_rings(reference)
    alpha_glc = tuple(local(reference, base_ring, c) for c in range(1, 6))

    def decode(m):
        rows = sugar_rings(m)
        assert len(rows) == 7
        rdCIPLabeler.AssignCIPLabels(m)
        pos = {i: (r, c) for r, row in enumerate(rows) for c, i in enumerate(row)}
        parent = {}
        for r, row in enumerate(rows):
            (out,) = set(neigh(m, row[1])) - set(row[:6])
            assert atomic(m, out) == 8
            partners = set(neigh(m, out)) - {row[1]}
            if partners:
                (atom,) = partners
                parent[r] = pos[atom]
            else:
                assert m.GetAtomWithIdx(out).GetTotalNumHs() == 1
        tree = {}
        for r, row in enumerate(rows):
            path = ()
            k = r
            while k in parent:
                k, s = parent[k]
                path = (s, *path)
                assert len(path) <= 6
            (out,) = set(neigh(m, row[2])) - set(row[:6])
            hands = tuple(local(m, row, c) * alpha_glc[c - 1] for c in range(1, 6))
            if atomic(m, out) == 7 and hands[1:] == (1, 1, 1, 1):
                (amide,) = set(neigh(m, out)) - {row[2]}
                assert [(6, 1), (8, 2)] == sorted(
                    (
                        atomic(m, n),
                        int(m.GetBondBetweenAtoms(amide, n).GetBondTypeAsDouble()),
                    )
                    for n in set(neigh(m, amide)) - {out}
                )
                sugar = "GlcNAc"
            else:
                assert atomic(m, out) == 8 and hands[1:] == (-1, 1, 1, 1)
                sugar = "Man"
            assert path not in tree
            tree[path] = [
                sugar,
                "α" if hands[0] == 1 else "β",
                m.GetAtomWithIdx(row[1]).GetProp("_CIPCode"),
            ]
        return tree

    trees = []
    mols = []
    for cid in CIDS:
        m = Chem.MolFromSmiles(refs[cid]["SMILES"])
        sd = next(iter(Chem.SDMolSupplier(str(DATA / "independent" / f"{cid}.sdf"))))
        assert Chem.MolToSmiles(m) == Chem.MolToSmiles(sd)
        assert Chem.MolToInchiKey(m) == refs[cid]["InChIKey"]
        trees.append(decode(m))
        mols.append(m)
    dec = Chem.MolFromSmiles(parsed[str(a)])
    assert (
        Chem.MolToSmiles(dec) == Chem.MolToSmiles(mols[0]) != Chem.MolToSmiles(mols[1])
    )
    assert trees[0] == decode(dec) and trees[0].keys() == trees[1].keys()
    assert [k for k in trees[0] if trees[0][k] != trees[1][k]] == [DIFF]
    assert trees[0][DIFF] == ["Man", "α", "R"] and trees[1][DIFF] == ["Man", "β", "S"]
    repair = record("repairs")[str(b)]
    (off,) = repair["offsets"]
    assert off == 112 and names[a][off] == "R"
    assert repair["diagnostic_name"] == names[a][:off] + "S" + names[a][off + 1 :]
    assert Chem.MolToSmiles(
        Chem.MolFromSmiles(repair["parsed_smiles"])
    ) == Chem.MolToSmiles(mols[1])
    return {
        "offset": off,
        "name": names[a],
        "trees": [[[list(k), *v] for k, v in t.items()] for t in trees],
    }


def render(data):
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.font_manager import FontProperties
    from matplotlib.lines import Line2D
    from matplotlib.patches import FancyBboxPatch
    from matplotlib.textpath import TextToPath

    ink = "#203746"
    sub = "#485e6c"
    accent = "#8d3c22"
    green = "#00a651"
    blue = "#0072bc"
    plt.rcParams.update(
        {"font.family": "DejaVu Sans", "pdf.fonttype": 42, "font.size": 9}
    )
    fig = plt.figure(figsize=(8.05, 5.45), facecolor="white")

    def text(x, y, s, size=9, **kw):
        return fig.text(
            x,
            y,
            s,
            fontsize=size,
            ha="left",
            va="center",
            color=kw.pop("color", ink),
            **kw,
        )

    def rule(x1, x2, y1, y2):
        fig.add_artist(
            Line2D(
                [x1, x2], [y1, y2], transform=fig.transFigure, lw=0.7, color="#ccd5d8"
            )
        )

    text(
        0.029,
        0.952,
        "Two mannose anomers share one PubChem systematic name",
        15.2,
        weight="bold",
    )
    text(
        0.03,
        0.899,
        "The only structural difference is C1 of the terminal mannose at path 4–4–6–3 from the reducing end.",
        9.15,
        color=sub,
    )
    positions = {
        (): (4.68, 0),
        (4,): (3.56, 0),
        (4, 4): (2.44, 0),
        (4, 4, 3): (1.28, -0.72),
        (4, 4, 6): (1.28, 0.63),
        (4, 4, 6, 3): (0.13, 1.16),
        (4, 4, 6, 6): (0.13, 0.21),
    }
    for idx, (cid, raw) in enumerate(zip(CIDS, data["trees"], strict=True)):
        tree = {tuple(k): (sugar, an, code) for k, sugar, an, code in raw}
        assert tree.keys() == positions.keys()
        x = 0.03 + idx * 0.505
        text(x, 0.818, chr(ord("A") + idx), 10, weight="bold", color=sub)
        text(x + 0.035, 0.818, "PubChem CID " + str(cid), 12, weight="bold")
        ax = fig.add_axes((x, 0.521, 0.449, 0.249))
        ax.set_xlim(-0.16, 4.98)
        ax.set_ylim(-1.07, 1.52)
        ax.axis("off")
        for path, (px, py) in positions.items():
            if not path:
                continue
            qx, qy = positions[path[:-1]]
            edge_colour = accent if path == DIFF else "#516774"
            ax.plot(
                [px, qx],
                [py, qy],
                lw=1.85 if path == DIFF else 1.1,
                color=edge_colour,
                zorder=1,
            )
            dy = (
                0.17
                if py == qy
                else 0.12
                if path in [(4, 4, 6, 3), (4, 4, 6)]
                else -0.15
            )
            # Keep the two labels at the left fork separated along both axes.
            ax.text(
                (px + qx) / 2,
                (py + qy) / 2 + dy,
                tree[path][1] + "1→" + str(path[-1]),
                fontsize=7.7,
                ha="center",
                va="center",
                color=edge_colour,
                weight="bold" if path == DIFF else "normal",
                bbox={"facecolor": "white", "edgecolor": "none", "pad": 0.35},
                zorder=2,
            )
        for path, (px, py) in positions.items():
            man = tree[path][0] == "Man"
            if path == DIFF:
                ax.scatter(
                    px,
                    py,
                    s=158,
                    facecolors="none",
                    edgecolors=accent,
                    linewidths=1.5,
                    zorder=3,
                )
            ax.scatter(
                px,
                py,
                s=68,
                marker="o" if man else "s",
                facecolors=green if man else blue,
                edgecolors=ink,
                linewidths=0.72,
                zorder=4,
            )
        ax.text(4.68, -0.33, "β-OH", fontsize=7.9, ha="center", va="center", color=sub)
        _, an, code = tree[DIFF]
        text(
            x,
            0.496,
            f"Marked terminal C1     {an}-D-Man     {code}",
            9.4,
            weight="bold",
            color=accent,
        )
    rule(0.502, 0.502, 0.49, 0.834)
    fig.add_artist(
        Line2D(
            [0.039],
            [0.432],
            marker="o",
            markersize=7,
            color=green,
            markeredgecolor=ink,
            markeredgewidth=0.6,
            transform=fig.transFigure,
            linestyle="none",
        )
    )
    text(0.053, 0.432, "D-mannose", 8.4)
    fig.add_artist(
        Line2D(
            [0.207],
            [0.432],
            marker="s",
            markersize=6.8,
            color=blue,
            markeredgecolor=ink,
            markeredgewidth=0.6,
            transform=fig.transFigure,
            linestyle="none",
        )
    )
    text(0.224, 0.432, "N-acetyl-D-glucosamine", 8.4)
    text(
        0.526, 0.432, "The reducing-end GlcNAc is β in both structures.", 8.3, color=sub
    )
    rule(0.03, 0.97, 0.39, 0.39)
    text(0.03, 0.35, "The identical 457-character name", 10.3, weight="bold")
    name = data["name"]
    # Wrap at existing chemical punctuation. Joining the lines restores the string byte for byte.
    lines = []
    while len(name) > 107:
        cut = max(i + 1 for i, c in enumerate(name[:107]) if c in "-]")
        lines.append(name[:cut])
        name = name[cut:]
    lines.append(name)
    assert "".join(lines) == data["name"] and len(lines) == 5
    offset = data["offset"]
    width = TextToPath().get_text_width_height_descent(
        "0", FontProperties(family="DejaVu Sans Mono", size=7.55), False
    )[0] / (72 * fig.get_figwidth())
    for i, line in enumerate(lines):
        text(
            0.03,
            0.296 - i * 0.035,
            line,
            7.55,
            fontfamily="DejaVu Sans Mono",
            color=sub,
        )
        if 0 <= offset < len(line):
            assert line[offset] == "R"
            text(
                0.03 + offset * width,
                0.296 - i * 0.035,
                "R",
                7.55,
                fontfamily="DejaVu Sans Mono",
                color=accent,
                bbox={
                    "facecolor": "#ffe5b5",
                    "edgecolor": accent,
                    "linewidth": 0.5,
                    "pad": 0.4,
                },
            )
        offset -= len(line)
    patch = FancyBboxPatch(
        (0.03, 0.03),
        0.94,
        0.093,
        boxstyle="round,pad=0.003,rounding_size=0.007",
        transform=fig.transFigure,
        facecolor="#eef4f2",
        edgecolor="none",
    )
    fig.add_artist(patch)
    text(
        0.049,
        0.095,
        "OPSIN 2.10.0 decodes this name as structure A, with α-D-Man at the marked C1.",
        10,
        weight="bold",
    )
    text(
        0.049,
        0.054,
        "Changing only character 113 (highlighted) from R to S makes OPSIN return structure B.",
        9.15,
    )
    fig.savefig(
        HERE / "figure.pdf",
        metadata={
            "Title": "Two mannose anomers share one PubChem systematic name",
            "CreationDate": None,
            "ModDate": None,
        },
    )
    fig.savefig(HERE / "figure.png", dpi=225)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--chem-python", help="optional Python interpreter containing RDKit"
    )
    parser.add_argument(
        "--audit-only", action="store_true", help="emit audited residue trees as JSON"
    )
    opts = parser.parse_args()
    if opts.audit_only:
        print(json.dumps(audit()))
    elif opts.chem_python:
        render(
            json.loads(
                subprocess.check_output(
                    [opts.chem_python, __file__, "--audit-only"], text=True
                )
            )
        )
    else:
        render(audit())
