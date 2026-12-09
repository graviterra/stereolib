"""Count AGL(1,5) representations of the original marked Wirtinger presentations.

Independent of free group identification, Tietze moves and Whitehead reduction.
Only the exact molecular diagram and its arc/vertex relations are shared.
See Nozaki, Palmer and Koda, §2.3 and Fig. 3, doi:10.1007/s11005-025-02004-0.
"""
import gzip
from itertools import product

from rdkit import Chem

from check_diether_peripheral_group import HUBS, PACKET, arcs, constitutional, diagram, grid

# Every affine permutation z |-> m*z+b, with z in F5 and m nonzero.
GROUP = tuple((m, b) for m in range(1, 5) for b in range(5))
ONE = GROUP.index((1, 0))
MUL = tuple(tuple(GROUP.index((m*n % 5, (m*c+b) % 5)) for n, c in GROUP)
            for m, b in GROUP)
INV = tuple(row.index(ONE) for row in MUL)
# Classes above multiplier other than 1 exhaust its fibre. A translation
# z -> z+b has class T if b is nonzero and lies in the identity class otherwise.
CLASSES = tuple("T" if m == 1 and b else str(m) for m, b in GROUP)
WANTED = ("4", "T", "T", "T", "T", "2")
REVERSE = {"1": "1", "2": "3", "3": "2", "4": "4", "T": "T"}


def count_presentations(n, relations, starts, wanted):
    """Enumerate all homomorphisms while imposing conjugacy classes on edge meridians."""
    assert starts == sorted(starts) and starts[0] == 1 and len(starts) == len(wanted)
    # The diagram reader allocates consecutive generators along each edge.
    # Under-arc relations conjugate adjacent meridians, so this is equivalent
    # to prescribing a conjugacy class just on its first arc.
    domains = {}
    for start, stop, name in zip(starts, starts[1:]+[n+1], wanted, strict=True):
        vals = frozenset(g for g, c in enumerate(CLASSES) if c == name)
        domains.update((i, vals) for i in range(start, stop))
    tables = []
    for rel in relations:
        scope = tuple(sorted({abs(letter) for letter in rel}))
        rows = []
        for row in product(*(domains[v] for v in scope)):
            assignment = dict(zip(scope, row, strict=True))
            value = ONE
            for letter in rel:
                g = assignment[abs(letter)]
                value = MUL[value][g if letter > 0 else INV[g]]
            if value == ONE:
                rows.append(row)
        tables.append((scope, rows))

    def complete(allowed):
        while True:
            changed = False
            for scope, rows in tables:
                remaining = [r for r in rows if all(g in allowed[v] for g, v in zip(r, scope))]
                if not remaining:
                    return 0
                for v, column in zip(scope, zip(*remaining), strict=True):
                    values = frozenset(column)
                    if values != allowed[v]:
                        allowed[v] = values
                        changed = True
            if not changed:
                break
        unknown = [v for v in allowed if len(allowed[v]) > 1]
        if not unknown:
            return 1
        v = min(unknown, key=lambda i: len(allowed[i]))
        return sum(complete({**allowed, v: frozenset((g,))}) for g in allowed[v])

    return complete(domains)


def observations(mol, normal):
    g = constitutional(mol)
    paths = arcs(g)
    n, rels, starts = diagram(grid(g, range(g.GetNumAtoms())), paths, normal)
    maps = g.GetSubstructMatches(g, uniquify=False, useChirality=False)
    assert len(maps) == 2
    results = []
    for reflected in (False, True):
        for swap in (False, True):
            perm, = (p for p in maps if (p[HUBS[0]] == HUBS[-1]) == swap)
            query = [None] * len(paths)
            for i, path in enumerate(paths):
                image = tuple(perm[v] for v in path)
                (j, direction), = ((k, d) for k, row in enumerate(paths)
                                   for d in (1, -1) if row[::d] == image)
                # A negative ambient map or negative edge traversal reverses
                # the positive meridian. Two reversals cancel.
                query[j] = REVERSE[WANTED[i]] if reflected != (direction < 0) else WANTED[i]
            assert all(query)
            results.append(count_presentations(n, rels, starts, query))
    return tuple(results)


def main():
    # Check the class descriptions directly from all 20 group conjugators.
    for g, name in enumerate(CLASSES):
        orbit = {MUL[MUL[h][g]][INV[h]] for h in range(len(GROUP))}
        assert orbit == {j for j, other in enumerate(CLASSES) if name == other}
        assert CLASSES[INV[g]] == REVERSE[name]
    normals = {"positive": ((-1, 1, 2), (0, -2, 1)),
               "negative": ((1, 1, 3), (-2, 1, 3))}
    seen = set()
    with gzip.open(PACKET, "rb") as f:
        for mol in Chem.ForwardSDMolSupplier(f, removeHs=False):
            tag = mol.GetProp("ParentState")
            if tag not in normals:
                continue
            local = mol.GetProp("OrderedCIP")
            assert (tag, local) not in seen
            seen.add((tag, local))
            for normal in (normals[tag] if local == "RRRR" else normals[tag][:1]):
                result = observations(mol, normal)
                if local == "RRRR":
                    print(tag, normal, result)
                assert result == {"positive": (100, 0, 0, 100),
                                  "negative": (100, 100, 0, 0)}[tag]
    assert seen == {(tag, "".join(letters)) for tag in normals
                    for letters in product("RS", repeat=4)}
    print("All 32 linked MMFF configurations reproduce their branch counts.")


if __name__ == "__main__":
    main()
