"""Check the finite witnesses, fixed windows and molecular controls for every size."""

import sys
from pathlib import Path

from check_halocycloalkane_priority import letters, molecule

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from every_size_ring_collision import uniform_witness
from halocycloalkane_priority import assignments

SMALL = (
    "RSSRRSSR",
    "RsSSRRSSR",
    "RSSSRRSSRR",
    "RSSRRSSRRSS",
    "RSSSRRRSSSRR",
    "RRRSSRRSSRRSS",
    "RSSSRRRRSSSSRR",
    "RSSRRRSSSRRRSSS",
)


def check():
    for n in range(8, 81):
        a, b = uniform_witness(n)
        k = n - 9
        target = (
            SMALL[n - 8]
            if n < 16
            else "SSRRSSR" + "S" * ((k + 1) // 2) + "R" * (k // 2) + "SR"
        )
        if n == 9:
            gaps = []
            for word in (a, b):
                i, j = [i for i, x in enumerate(word) if x == "1"]
                gaps.append(min(j - i, n + i - j))
            assert gaps == [3, 4]
        else:
            assert a.count("1") not in {b.count("1"), n - b.count("1")}
        for word in (a, b):
            for atoms in [(17,) * n] if n % 2 else [(17,) * n, (9, 17) * (n // 2)]:
                hands = tuple(x == "1" for x in word)
                rows = assignments(atoms, hands)
                assert "".join(r.descriptor for r in rows) == target
                if n <= 18:
                    mol = molecule(atoms, hands)
                    assert "".join(letters(mol, range(n))) == target
                if n >= 16:
                    boundary = [*range(8), n - 3, n - 2, n - 1]
                    expected = (
                        (2, 4, 2, 2, 4, 2, 5, 6, 4, 3, 3)
                        if word == a
                        else (3, 2, 2, 6, 3, 6, 3, 4, 3, 2, 2)
                    )
                    assert tuple(rows[i].distance for i in boundary) == expected
    print("Verified sizes 8–80, including molecular CIP checks for sizes 8–18.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    check()
