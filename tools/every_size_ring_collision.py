"""Explicit same-indexed descriptor collisions on uniform saturated halogen rings."""

_SMALL = (
    ("00010010", "11001100"),
    ("000010010", "000100001"),
    ("0000100100", "1101000010"),
    ("10100001000", "11001010000"),
    ("000010000100", "110100000010"),
    ("0000010001001", "1010100010000"),
    ("00010000000010", "11010000000010"),
    ("101000000100000", "111000001000000"),
)


def uniform_witness(n: int) -> tuple[str, str]:
    """Return inequivalent hand words with equal descriptors for every n >= 8.

    Use the frame (previous, next, halogen, H). The pair also works for any
    strictly alternating halogens around an even ring.
    """
    if type(n) is not int or n < 8:
        raise ValueError("Expected an integer ring size of at least eight")
    if n < 16:
        return _SMALL[n - 8]
    tail = "1" * (n - 9) + "00"
    return "0100000" + tail, "1111000" + tail
