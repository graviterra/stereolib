"""Recover fully specified uniform CHCl ring configurations from relative chlorine faces.

The first ring carbon is the reference. One 'c' or 't' follows for every other
carbon in order. Output representatives are canonical under cyclic atom relabelling.
"""

from dataclasses import dataclass

from halocycloalkane_priority import assignments


def _representative(bits):
    # Reversing the traversal exchanges previous and next at every centre.
    rev = bits[::-1].translate(str.maketrans("01", "10"))
    return min(s[i:] + s[:i] for s in (bits, rev) for i in range(len(s)))


@dataclass(frozen=True)
class Recovery:
    configurations: tuple[str, ...]
    # With no anchor: first informative zero-based site, if a mirror choice remains.
    anchor_site: int | None


def recover(relative: str, anchor: tuple[int, str] | None = None) -> Recovery:
    """Recover compatible molecular classes, optionally anchoring one indexed R or S.

    An incompatible anchor gives an empty result. No anchor and two results give
    an enantiomer pair and a suggested site for a discriminating R/S observation.
    The returned words use canonical numbering, while anchor indices always use
    the supplied numbering. Here 'r' at position zero means reference ligand.
    """
    if (not isinstance(relative, str) or len(relative) < 3 or relative[0] != "r"
            or any(v not in "ct" for v in relative[1:])):
        raise ValueError("Expected r followed by at least two cis/trans letters c or t")
    n = len(relative)
    if anchor is not None and not (
        isinstance(anchor, tuple) and len(anchor) == 2 and type(anchor[0]) is int
        and 0 <= anchor[0] < n and anchor[1] in ("R", "S")
    ):
        raise ValueError("Expected a zero-based index and uppercase R or S")
    initial = tuple(v == "t" for v in relative)
    candidates = set()
    informative = None
    for hands in (initial, tuple(not v for v in initial)):
        labels = assignments((17,) * n, hands)
        if anchor is not None and labels[anchor[0]].descriptor != anchor[1]:
            continue
        candidates.add(_representative("".join("1" if v else "0" for v in hands)))
        informative = next((i for i, row in enumerate(labels)
                            if row.descriptor in ("R", "S")), None)
    if len(candidates) == 2 and informative is None:
        raise AssertionError("A chiral CHCl ring must have an uppercase site")
    return Recovery(tuple(sorted(candidates)), informative if len(candidates) == 2 else None)
