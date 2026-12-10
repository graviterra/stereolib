"""Replay rooted path certificates against the complete physical connection tables."""
import json
import sys
from pathlib import Path

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_rule1a_reporter import from_smiles
from rooted_path_reconstruction import observe_spine, reconstruct


def check_physical(mol, path):
    rows = observe_spine(mol, path)
    graph = reconstruct(json.loads(json.dumps(rows)))
    expanded = Chem.AddHs(mol)
    root, port = path[:2]
    component = {port}
    queue = [port]
    for i in queue:
        for n in expanded.GetAtomWithIdx(i).GetNeighbors():
            j = n.GetIdx()
            if j != root and j not in component:
                component.add(j)
                queue.append(j)
    heavy = {i for i in component if expanded.GetAtomWithIdx(i).GetAtomicNum() != 1}
    assert heavy == set(path[1:])
    assert (graph["root"], graph["port"]) == (0, 1)
    assert graph["elements"] == [expanded.GetAtomWithIdx(i).GetAtomicNum() for i in path]
    assert graph["hydrogens"] == [None] + [
        sum(n.GetAtomicNum() == 1 for n in expanded.GetAtomWithIdx(i).GetNeighbors())
        for i in path[1:]
    ]
    index = {i: depth for depth, i in enumerate(path)}
    edges = {
        tuple(sorted((index[b.GetBeginAtomIdx()], index[b.GetEndAtomIdx()])))
        for b in expanded.GetBonds()
        if b.GetBeginAtomIdx() in index and b.GetEndAtomIdx() in index
    }
    assert set(graph["edges"]) == edges
    return rows, len(edges) - len(path) + 1


def carbon_ladder(width):
    """Two carbon chains with a single rung in each column; read the outside perimeter."""
    rw = Chem.RWMol()
    for _ in range(2 * width):
        rw.AddAtom(Chem.Atom(6))
    for i in range(2 * width - 1):
        rw.AddBond(i, i + 1, Chem.BondType.SINGLE)
    # The central bond of the consecutive path already supplies the last rung.
    for i in range(width - 1):
        rw.AddBond(i, 2 * width - 1 - i, Chem.BondType.SINGLE)
    mol = rw.GetMol()
    Chem.SanitizeMol(mol)
    return mol


def rejects(action, expected):
    try:
        action()
    except ValueError as exc:
        assert expected in str(exc), (expected, str(exc))
    else:
        raise AssertionError(f"Expected rejection containing {expected!r}")


def main():
    cubane = from_smiles("BrC12C3C4C1C5C2C3C45")
    path = tuple(range(1, 9))
    cube_rows, rank = check_physical(cubane, path)
    assert rank == 5
    # Br is accessible only through the root; two independent edges return to it.
    assert sum(0 in row["returns"] for row in cube_rows) == 2
    assert any(len(row["returns"]) > 1 for row in cube_rows)
    reverse_order = list(reversed(range(cubane.GetNumAtoms())))
    permuted = Chem.RenumberAtoms(cubane, reverse_order)
    assert check_physical(permuted, [reverse_order.index(i) for i in path])[0] == cube_rows

    bicyclo = from_smiles("CC1CC2CCC1CC2")
    _, rank = check_physical(bicyclo, list(range(9)))
    assert rank == 2
    # An O at a nonjunction and a terminal halogen are real heavy observations.
    check_physical(from_smiles("CC1OC2CCC1CC2F"), list(range(10)))
    # Only the single bonds in the chosen component matter at an alkene root.
    check_physical(from_smiles("C=CCO"), [1, 2, 3])
    check_physical(from_smiles("C[13CH2]O[2H]"), [0, 1, 2])

    for width in (3, 4, 8, 32, 128):
        _, rank = check_physical(carbon_ladder(width), list(range(2 * width)))
        assert rank == width - 1

    # This ray ends at a real terminal carbon, but it missed the branch at depth 1.
    partial = observe_spine(from_smiles("CC(C)CC"), [0, 1, 3, 4])
    rejects(lambda: reconstruct(partial), "not exhausted")
    # Preserve local H counts and forward counts while redirecting a cube chord.
    tampered = [row.copy() for row in cube_rows]
    tampered[-1]["returns"] = [0, 2]
    rejects(lambda: reconstruct(tampered), "not exhausted")
    tampered[-1]["returns"] = [2, 2]
    rejects(lambda: reconstruct(tampered), "distinct")
    tampered[-1]["returns"] = [6, 2]
    rejects(lambda: reconstruct(tampered), "non-parent")
    tampered = [row.copy() for row in cube_rows]
    tampered[0]["hydrogens"] += 1
    rejects(lambda: reconstruct(tampered), "saturation")
    rejects(lambda: observe_spine(bicyclo, [0, 1, 0]), "simple")
    rejects(lambda: observe_spine(from_smiles("CC=O"), [0, 1, 2]), "saturated")
    print("Recovered cubane, bicyclo[2.2.2]octane, labelled controls and carbon ladders through rank 127.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
