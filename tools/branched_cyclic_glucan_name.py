"""Substitutive names for directed (1→4) glucan cycles bearing one (1→6) glucose at each anchor."""

from argparse import ArgumentParser
from collections import defaultdict

from cyclic_glucan_name import MAX_RESIDUES, numeric_term, parent_numbering
from glucopyranose_tree_cip import network_descriptors


def branched_cyclic_glucan_name(
    anchors: str, leaves: str, anchor_anomers: str, leaf_anomers: str
) -> str:
    """Name aligned D/L and a/b tracks in the direction of glycosyl donation."""
    n = len(anchors)
    if (
        not 2 <= n <= MAX_RESIDUES
        or any(len(track) != n for track in (leaves, anchor_anomers, leaf_anomers))
        or set(anchors + leaves) - set("DL")
        or set(anchor_anomers + leaf_anomers) - set("ab")
    ):
        raise ValueError(
            f"Supply four aligned tracks of length 2–{MAX_RESIDUES}, using D/L and a/b."
        )
    edges = [(i, (i + 1) % n, 4) for i in range(n)] + [(n + i, i, 6) for i in range(n)]
    inversions = [
        (i, c)
        for i, (h, a) in enumerate(
            zip(anchors + leaves, anchor_anomers + leaf_anomers, strict=True)
        )
        for c in range(1, 6)
        if (h == "L") != (c == 1 and a == "b")
    ]
    words = network_descriptors(2 * n, edges, inversions)

    def stereo(frame):
        parent = tuple(
            words[r][int(atom[1]) - 1] for r, atom in frame if atom.startswith("C")
        )
        attached = tuple(words[n + r] for r, atom in frame if atom == "C5")
        return parent, attached

    # A periodic parent can tie at several starts; compare its leaves in parent-locant order.
    frame = min((parent_numbering(n, i) for i in range(n)), key=stereo)
    locants = list(enumerate(frame, 1))
    chiral = ",".join(
        f"{i}{words[r][int(atom[1]) - 1]}"
        for i, (r, atom) in locants
        if atom.startswith("C")
    )
    groups = defaultdict(list)
    for i, (r, atom) in locants:
        if atom == "C5":
            groups[words[n + r]].append(str(i))
    branches = []
    for word, positions in sorted(groups.items()):
        labels = ",".join(f"{k}{letter}" for k, letter in enumerate(word, 2))
        glucosyl = f"({labels})-3,4,5-trihydroxy-6-(hydroxymethyl)oxan-2-yl"
        count = len(positions)
        mult = {1: "", 2: "bis", 3: "tris"}.get(count, numeric_term(count) + "kis")
        branches.append(f"{','.join(positions)}-{mult}[[{glucosyl}]oxymethyl]")
    oxy = ",".join(str(i) for i, (_, atom) in locants if atom.startswith("O"))
    ol = ",".join(str(i) for i in range(5 * n + 1, 7 * n + 1))
    secondary = "".join(f".2^{i},{i + 3}" for i in range(3, 5 * n - 2, 5))
    bridges = f"[{5 * n - 4}.2.2{secondary}]"
    return (
        f"({chiral})-{'-'.join(branches)}-{oxy}-{numeric_term(2 * n)}oxa"
        f"{numeric_term(n + 1)}cyclo{bridges}{numeric_term(7 * n)[:-1]}ane-"
        f"{ol}-{numeric_term(2 * n).removesuffix('a')}ol"
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("anchors", help="D/L anchor hands")
    parser.add_argument(
        "leaves", help="D/L terminal glucose hands at the corresponding anchors"
    )
    parser.add_argument("anchor_anomers", help="a/b anchor anomers")
    parser.add_argument("leaf_anomers", help="a/b terminal glucose anomers")
    args = parser.parse_args()
    print(
        branched_cyclic_glucan_name(
            args.anchors, args.leaves, args.anchor_anomers, args.leaf_anomers
        )
    )
