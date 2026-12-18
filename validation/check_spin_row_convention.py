"""One physical mark in Blocks.standard, no padding. Run with Python 3 and SymPy.

Compare the explicit signed rows with all solutions of the equations on p. 2
of Graviterra, One binary decoder, every rank gap (14 December 2026).
We use the equations alone. This h=5 graph has eight edges and its 2-by-2
component violates the earlier exclusion of even selections of size two.
https://github.com/graviterra/stereolib/blob/main/docs/research-notes/one-decoder.pdf
"""

from collections.abc import Iterator
from itertools import product

from sympy import ZZ, Matrix
from sympy.matrices.normalforms import smith_normal_form

H = 5
EDGES = ((0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 4), (4, 4))


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def explicit_rows() -> Matrix:
    """Pin u=1. Order the rows R_0,...,R_4,T_0,...,T_4."""
    rows = []
    for side, v in enumerate((1, -1)):
        for vertex in range(H):
            row = [1, v]
            for edge in EDGES:
                sign = -1 if edge[side] == vertex else 1
                row.extend((sign, v * sign))
            rows.append(row)
    return Matrix(rows)


def solutions() -> Iterator[
    tuple[tuple[int, tuple[int, ...], tuple[int, ...]], list[int]]
]:
    """Every vertex is incident, so z=(p+q)/2 and w=(p-q)/2 lie in {-1,0,1}."""
    for v in (1, -1):
        for z in product((-1, 0, 1), repeat=H):
            if 2 * sum(z) != (H - 2) * (1 + v):
                continue
            for w in product((-1, 0, 1), repeat=H):
                if 2 * sum(w) != (H - 2) * (1 - v):
                    continue
                row = [1, v]
                for i, j in EDGES:
                    row.extend((z[i] + w[j], z[i] - w[j]))
                if all(abs(a) == 1 for a in row):
                    yield (v, z, w), row


def generators(rows: Matrix) -> Matrix:
    """Reversals supply the pin itself. Differences from it generate the rest."""
    pin = rows.row(0)
    differences = [(rows.row(i) - pin) / 2 for i in range(1, rows.rows)]
    return Matrix.vstack(pin, *differences)


def factors(gamma: Matrix) -> list[int]:
    diagonal = smith_normal_form(gamma, domain=ZZ).diagonal()
    return [abs(int(d)) for d in diagonal if d]


def bit(row: Matrix) -> int:
    """Read u+v+p+q on the first edge, (0,0)."""
    return int(sum(row[:4])) % 2


def main() -> None:
    rows = explicit_rows()
    by_parameters = dict(solutions())
    full = Matrix(list(by_parameters.values()))
    require((rows.rows, full.rows) == (10, 14), "wrong pinned row counts")
    require(all(row in full.tolist() for row in rows.tolist()), "missing rows")
    # Equal real spans give the same lattice L of integral points.
    require(rows.rank() == full.rank() == 2 * H, "span changed")
    extra = Matrix([by_parameters[1, (0, 0, 1, 1, 1), (1, -1, 0, 0, 0)]])
    r0, r1, t0, t1 = (rows.row(i) for i in (0, 1, H, H + 1))
    require(2 * extra == r0 + r1 - t0 + t1, "wrong row expansion")
    witness = (extra - r0) / 2
    require(all(a.is_Integer for a in witness), "nonintegral witness")
    gamma = generators(rows)
    require(
        all(bit(gamma.row(i)) == 0 for i in range(gamma.rows)), "bit varies on Gamma"
    )
    require(bit(witness) == 1, "missing class")
    before = factors(gamma)
    after = factors(gamma.col_join(witness))
    require(before == [1] * 9 + [2], "wrong initial factors")
    require(after == factors(generators(full)) == [1] * 10, "wrong final factors")
    print(f"Pinned rows: {rows.rows} explicit, {full.rows} from the equations alone")
    print("Common span rank: 10. Witness bit at (0,0): 1")
    print("Smith factors:", before, "->", after)
    print("Quotient order: 2 -> 1 after adding one row and its reversal")


if __name__ == "__main__":
    main()
