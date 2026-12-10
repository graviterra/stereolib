"""Inverse of the indexed descriptor map for saturated rings with achiral pendants."""

from dataclasses import dataclass
from itertools import product

from branched_cycloalkane_stereo import _pendant_key, assignments


@dataclass(frozen=True)
class Recovery:
    """Representatives use the supplied clockwise frame ('.', '0', '1')."""

    configurations: tuple[str, ...]
    tied_sites: tuple[int, ...]
    candidates_checked: int


def recover(pairs, descriptors):
    """Recover signed molecular classes matching all indexed R/S/r/s/None entries.

    None is an observed absence of a descriptor. Constitutionally equal pendants
    may be supplied in any child order. Distinct pendants may be supplied in
    either order, including different orders at symmetry-related sites.
    """
    pairs, target = tuple(pairs), tuple(descriptors)
    n = len(pairs)
    if (
        n < 3
        or len(target) != n
        or any(x not in ("R", "S", "r", "s", None) for x in target)
        or any(not isinstance(p, (tuple, list)) or len(p) != 2 for p in pairs)
    ):
        raise ValueError("Expected two pendants and one indexed descriptor per site")
    sides = [tuple(map(_pendant_key, p)) for p in pairs]
    colors = [tuple(sorted(p)) for p in sides]
    h = [None if a == b else False for a, b in sides]
    baseline = assignments(pairs, h)
    tied = tuple(
        i for i, row in enumerate(baseline) if h[i] is not None and row.rule != "1a"
    )
    for i, row in enumerate(baseline):
        if h[i] is None:
            if target[i] is not None:
                return Recovery((), tied, 0)
        elif row.rule == "1a":
            if target[i] not in ("R", "S"):
                return Recovery((), tied, 0)
            h[i] = target[i] != row.descriptor

    # Each destination j reads source (offset + step*j) % n. A reflection
    # swaps the two ring slots. An opposite side ordering swaps the other two.
    actions = []
    for step in (1, -1):
        for offset in range(n):
            indices = [(offset + step * j) % n for j in range(n)]
            if all(colors[i] == colors[j] for j, i in enumerate(indices)):
                actions.append(
                    [
                        (i, (step < 0) ^ (sides[i] != sides[j]))
                        for j, i in enumerate(indices)
                    ]
                )

    classes = set()
    for choices in product((False, True), repeat=len(tied)):
        for i, choice in zip(tied, choices):
            h[i] = choice
        if tied and tuple(r.descriptor for r in assignments(pairs, h)) != target:
            continue
        classes.add(
            min(
                "".join(
                    "." if h[i] is None else str(int(h[i] ^ flip)) for i, flip in action
                )
                for action in actions
            )
        )
    return Recovery(tuple(sorted(classes)), tied, 2 ** len(tied))
