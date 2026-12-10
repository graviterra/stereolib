"""Check the unrestricted inverse on small rings and the 48-ring certificate."""

import argparse
import sys
from collections import defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from halocycloalkane_priority import assignments
from ring_cip_inverse_count import C, W, inverse, molecular_classes


def check_small():
    for n in range(3, 9):
        expected = defaultdict(list)
        for digits in product("01", repeat=n):
            assignments_at_sites = assignments([17] * n, [d == "1" for d in digits])
            labels = [site.descriptor for site in assignments_at_sites]
            expected["".join(label or "-" for label in labels)].append("".join(digits))
        targets = set(map("".join, product("RS", repeat=n))) | set(expected)
        targets.update(("-" * n, "r" * n, "s" * n, "R" + "-" * (n - 1)))
        if n <= 4:
            targets.update(map("".join, product("RSrs-", repeat=n)))
        for target in targets:
            assert inverse(target)[0] == expected[target]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for verification")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rdkit", action="store_true", help="replay all accepted 48-carbon molecular graphs")
    options = parser.parse_args()
    check_small()
    sample, _ = inverse("RRSSRRSS")
    classes = molecular_classes(sample)
    assert sorted(count for _, _, count, _ in classes) == [1, 4]
    assert all(key == mirror and witness in sample for key, witness, _, mirror in classes)
    sample, _ = inverse("RSRRSRSS")
    classes = molecular_classes(sample)
    assert len(classes) == 3 and sum(key == mirror for key, _, _, mirror in classes) == 1
    assert {row[0] for row in classes} == {row[3] for row in classes}
    words, widths = inverse(W + C)
    digest = sha256("".join(w + "\n" for w in words).encode("ascii")).hexdigest()
    assert digest == "b85f2536d10a2c258a2238d76f6c1ae7d343702470ba60481f9a45f623bec4ba"
    assert max(widths) == 9782 and len(words) == 1287
    assert sum(word == word[::-1] for word in words) == 41
    if options.rdkit:
        from check_halocycloalkane_priority import letters, molecule, rdBase

        for word in words:
            graph = molecule([17] * 48, [d == "1" for d in word])
            assert letters(graph, range(48)) == list(W + C)
        print(f"RDKit {rdBase.rdkitVersion} agreed on all {48 * len(words)} accepted sites.")
    print("Small-ring fibres at sizes 3 through 8 and the 48-carbon certificate passed.")
