"""Check exact fixed-focus R/S/r/s/equivalence counts on uniform numbered CHCl rings."""

from collections import Counter
from itertools import product

from check_halocycloalkane_priority import letters, molecule
from partial_branched_ring_stereo import descriptor_counts
from rdkit import rdBase


def counts(n):
    m = n // 2
    lower_both = 2**m
    absent = 2**m if n % 2 else 0
    upper_each = (2 ** (n - 1) - lower_both - absent) // 2
    return +Counter(
        {
            "r": lower_both // 2,
            "s": lower_both // 2,
            None: absent,
            "R": upper_each,
            "S": upper_each,
        }
    )


def main():
    panel = []
    total = 0
    for n in range(3, 12):
        observed = Counter()
        for bits in product((False, True), repeat=n - 1):
            h = (False,) + bits
            (result,) = letters(molecule([17] * n, h), [0])
            observed[result] += 1
            if n == 5 and not h[2]:
                panel.append(result)
        assert observed == counts(n)
        total += sum(observed.values())
    for n in (*range(3, 12), 33, 34):
        expected = counts(n)
        partial = descriptor_counts([(17, 1)] * n, [False] + [None] * (n - 1))
        # Ordered side pair is (Cl,H), the same as the frame in this study.
        assert partial[0] == expected
        all_unknown = descriptor_counts([(17, 1)] * n, [None] * n)
        assert all(
            site == {q: 2 * c for q, c in expected.items()} for site in all_unknown
        )
    assert panel == ["s", "R", "R", None, "S", "r", None, "S"]
    print(
        f"RDKit {rdBase.rdkitVersion}: all {total} completions for n=3..11 reproduced the exact counts; all five pentagon outcomes verified."
    )


if __name__ == "__main__":
    main()
