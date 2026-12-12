"""Count distinct supports of records specifying at most one value per registered site.

Read JSON from a file or stdin. Use {"rows":[["E","E"],["Z","Z"]]} for a
nonempty finite table of realizations. By default only observed values may be
specified. Supply "domains":[["E","Z"],...] to include absent values. Duplicate
rows are different realizations sharing all observations. Alternatively use
{"binary_columns":[1,2,3]} for binary linear readouts of independent latent bits:
entry j is the unsigned bit mask of coefficients for site j. Here support size
counts distinct observable words. With k latent bits and joint rank r each
word represents 2^(k-r) latent realizations. Fixed affine offsets relabel
values and leave the counts unchanged. Both modes can require
exponential time and space in the number of distinct records or flats.
"""
import argparse
import json
import sys
from collections import Counter
from pathlib import Path


def table_records(rows, domains=None):
    if not isinstance(rows, list) or not rows or not all(isinstance(r, list) for r in rows):
        raise ValueError("rows must be a nonempty list of lists")
    width = len(rows[0])
    if any(len(r) != width or any(not isinstance(v, str) for v in r) for r in rows):
        raise ValueError("rows must have equal width and string-valued entries")
    if domains is None:
        domains = [sorted(set(col)) for col in zip(*rows)]
    if (not isinstance(domains, list) or len(domains) != width or
            any(not isinstance(d, list) or not d or any(not isinstance(v, str) for v in d)
                for d in domains)):
        raise ValueError("supply a nonempty string domain for each site")
    supports = {(1 << len(rows)) - 1}
    for i, values in enumerate(domains):
        fibres = dict.fromkeys(values, 0)
        for j, row in enumerate(rows):
            if row[i] not in fibres:
                raise ValueError(f"site {i} contains a value outside its domain")
            fibres[row[i]] |= 1 << j
        additions = {support & fibre for support in supports for fibre in fibres.values()}
        supports.update(additions)
    return dict(sorted(Counter(s.bit_count() for s in supports).items()))


def extend_basis(basis, column):
    """Canonical reduced XOR basis, using highest set bits as pivots."""
    for row in basis:
        if column & (1 << (row.bit_length() - 1)):
            column ^= row
    if not column:
        return basis
    pivot = 1 << (column.bit_length() - 1)
    reduced = [row ^ column if row & pivot else row for row in basis]
    return tuple(sorted([column, *reduced], reverse=True))


def affine_records(columns):
    if not isinstance(columns, list) or any(type(c) is not int or c < 0 for c in columns):
        raise ValueError("binary_columns must be nonnegative integer masks")
    flats = {()}
    for column in columns:
        additions = {extend_basis(basis, column) for basis in flats}
        flats.update(additions)
    ranks = Counter(map(len, flats))
    rank = max(ranks)
    histogram = {2 ** (rank - r): count * 2 ** r for r, count in ranks.items()}
    if rank < len(columns):
        histogram[0] = 1
    return dict(sorted(histogram.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path)
    args = parser.parse_args()
    try:
        raw = args.input.read_text() if args.input else sys.stdin.read()
        data = json.loads(raw)
        if not isinstance(data, dict):
            raise TypeError("expected a JSON object")
        if set(data) == {"binary_columns"}:
            counts = affine_records(data["binary_columns"])
            unit = "distinct_observed_words"
        elif set(data) in ({"rows"}, {"rows", "domains"}):
            counts = table_records(data["rows"], data.get("domains"))
            unit = "realization_rows"
        else:
            raise ValueError("supply rows with optional domains or binary_columns")
        print(json.dumps({"distinct_records": sum(counts.values()), "support_size_unit": unit,
                          "by_support_size": counts}))
    except (TypeError, ValueError, OSError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    main()
