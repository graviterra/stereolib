"""Assign ordinary C=C labels from separately rooted Rule 1a comparisons when strict.

The returned molecule is a copy. Other assignments come from RDKit. Each
eligible bond has a report identifying its source, winning carrier atoms
and first deciding spheres. The fresh calculation supports neutral closed-
shell H/C/N/O/halogen graphs under the repository's neutral mancude model.
Input atoms retain their indices; added hydrogens have appended indices.
"""
import argparse
import json
from collections import deque

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

from neutral_mancude import _localized, effective_copy_labels
from polycyclic_alkene_priority import _compare


SAME = (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ)
OPPOSITE = (Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)


def _ordinary(bond):
    return (bond.GetBondType() == Chem.BondType.DOUBLE and bond.GetStereo() in SAME + OPPOSITE
            and all(atom.GetAtomicNum() == 6 and all(
                b.GetIdx() == bond.GetIdx() or b.GetBondType() == Chem.BondType.SINGLE
                for b in atom.GetBonds()) for atom in (bond.GetBeginAtom(), bond.GetEndAtom())))


def _check_directions(mol):
    """Check all directional carriers, including a second slash at the same end."""
    up, down = Chem.BondDir.ENDUPRIGHT, Chem.BondDir.ENDDOWNRIGHT
    for bond in mol.GetBonds():
        if bond.GetBondType() != Chem.BondType.DOUBLE:
            continue
        ends = (bond.GetBeginAtom(), bond.GetEndAtom())
        if any(a.GetAtomicNum() != 6 for a in ends):
            continue
        refs = tuple(bond.GetStereoAtoms())
        specified = bond.GetStereo() in SAME + OPPOSITE
        if specified and len(refs) != 2:
            raise ValueError(f"invalid stereo carriers at bond {bond.GetIdx()}")
        sides = []
        for i, end in enumerate(ends):
            atom = end.GetIdx()
            carriers = [b for b in end.GetBonds() if b.GetIdx() != bond.GetIdx()]
            if specified and not any(b.GetOtherAtomIdx(atom) == refs[i] for b in carriers):
                raise ValueError(f"invalid stereo carriers at bond {bond.GetIdx()}")
            signed = [b for b in carriers if b.GetBondDir() in (up, down)]
            if signed:
                ref = refs[i] if specified else signed[0].GetOtherAtomIdx(atom)
                slopes = {((b.GetBeginAtomIdx() == atom) == (b.GetBondDir() == up))
                          ^ (b.GetOtherAtomIdx(atom) != ref) for b in signed}
                if len(slopes) != 1:
                    raise ValueError(f"conflicting carrier directions at bond {bond.GetIdx()}")
                sides.append(slopes.pop())
        if specified and len(sides) == 2 and (sides[0] == sides[1]) != (bond.GetStereo() in SAME):
            raise ValueError(f"carrier directions disagree with stereo at bond {bond.GetIdx()}")


def _prepare(mol):
    if (Chem.GetMolSubstanceGroups(mol) or mol.GetStereoGroups() or mol.HasProp("_molLinkNodes")
            or any(b.HasProp("_MolFileBondAttach") for b in mol.GetBonds())):
        raise ValueError("grouped or variable records require a separate model")
    local = _localized(mol)
    copies = list(effective_copy_labels(local))
    full = Chem.AddHs(local)
    copies.extend([()] * (full.GetNumAtoms() - len(copies)))
    z = [a.GetAtomicNum() for a in full.GetAtoms()]
    adj = [tuple(n.GetIdx() for n in a.GetNeighbors()) for a in full.GetAtoms()]
    return z, adj, copies


def _return_routes(adj, u, v, left, right):
    """Shortest exterior routes by first and last carrier, with multiplicity."""
    rows = []
    for start in left:
        distance = {start: 0}
        count = {start: 1}
        queue = deque([start])
        while queue:
            a = queue.popleft()
            for b in adj[a]:
                if b == u or b == v:
                    continue
                d = distance[a] + 1
                if b not in distance:
                    distance[b] = d
                    count[b] = count[a]
                    queue.append(b)
                elif distance[b] == d:
                    count[b] += count[a]
        rows.append([{"bonds": distance[w] + 2, "paths": count[w]} if w in distance
                     else {"bonds": None, "paths": 0} for w in right])
    return rows


def _end(graph, root, partner, budget):
    z, adj, copies = graph
    ports = tuple(n for n in adj[root] if n != partner)
    if len(ports) != 2:
        raise ValueError("ordinary alkene end must have two exterior carriers")
    # Each path keeps its parent occurrence. Duplicate nodes are terminal
    # by construction. A visited atom on another branch does not close this one.
    atoms = list(ports)
    labels = [z[v] for v in ports]
    parents = [-1, -1]
    edges = [(), ()]
    frontier = [0, 1]
    depth = checkpoint = 1

    def result(status, sign=0, sphere=None):
        return {"root": root, "ports": ports, "status": status,
                "senior": (ports[0] if sign > 0 else ports[1]) if sign else None,
                "sphere": sphere, "occurrences": len(labels), "complete_spheres": depth}

    def compare():
        _, sign, sphere = _compare(labels, [0]*len(labels), edges, (0, 1), depth-1,
                                   atomic_only=True)
        return result("strict", sign, sphere) if sign else None

    while True:
        if depth == checkpoint:
            decided = compare()
            if decided:
                return decided
            checkpoint *= 2
        next_count = sum(len(adj[atoms[i]]) - 1 + len(copies[atoms[i]]) for i in frontier)
        if not next_count:
            return compare() or result("tie")
        if len(labels) + next_count > budget:
            # Every earlier sphere is complete, even when the next checkpoint
            # lies beyond the budget. A truncated equality cannot certify a tie.
            return compare() or result("budget")
        following = []
        for i in frontier:
            v = atoms[i]
            parent = parents[i]
            prev = root if parent < 0 else atoms[parent]
            begin = len(labels)
            for w in adj[v]:
                if w == prev:
                    continue
                ancestor = parent
                while ancestor >= 0 and atoms[ancestor] != w:
                    ancestor = parents[ancestor]
                if w != root and ancestor < 0 and (len(adj[w]) > 1 or copies[w]):
                    following.append(len(labels))
                atoms.append(w)
                labels.append(z[w])
            for charge in copies[v]:
                atoms.append(-1)
                labels.append(charge)
            edges[i] = tuple(range(begin, len(labels)))
            added = len(labels) - begin
            parents.extend([i] * added)
            edges.extend([()] * added)
        frontier = following
        depth += 1


def assign(mol, *, max_occurrences=100_000):
    """Return (labelled copy, reports); the occurrence budget applies per end."""
    if mol is None or not mol.GetNumAtoms():
        raise ValueError("expected a nonempty molecular record")
    if type(max_occurrences) is not int or max_occurrences < 2:
        raise ValueError("max_occurrences must be an integer of at least two")
    _check_directions(mol)
    output = Chem.Mol(mol)
    for obj in (*output.GetAtoms(), *output.GetBonds()):
        if obj.HasProp("_CIPCode"):
            obj.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(output)
    targets = [b for b in mol.GetBonds() if _ordinary(b)]
    reports = []
    if not targets:
        return output, reports
    try:
        graph = _prepare(mol)
    except (ValueError, RuntimeError) as exc:
        graph = None
        reason = str(exc)
    for bond in targets:
        index = bond.GetIdx()
        out = output.GetBondWithIdx(index)
        stock = out.GetProp("_CIPCode") if out.HasProp("_CIPCode") else None
        report = {"bond": index, "stock": stock, "descriptor": stock}
        if graph is None:
            report.update(status="stock_domain", reason=reason)
        else:
            u, v = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
            ends = (_end(graph, u, v, max_occurrences), _end(graph, v, u, max_occurrences))
            refs = tuple(bond.GetStereoAtoms())
            if len(refs) != 2 or any(ref not in end["ports"] for ref, end in zip(refs, ends, strict=True)):
                raise ValueError(f"invalid stereo carriers at bond {index}")
            report["ends"] = ends
            routes = _return_routes(graph[1], u, v, ends[0]["ports"], ends[1]["ports"])
            report["return_routes"] = routes
            distances = [entry["bonds"] for row in routes for entry in row if entry["paths"]]
            first = min(distances) + 1 if distances else None
            report["first_history_sphere"] = first
            if first is not None:
                report["first_return_occurrences_per_end"] = sum(
                    entry["paths"] for row in routes for entry in row if entry["bonds"] == first - 1)
            else:
                report["first_return_occurrences_per_end"] = 0

            if all(end["status"] == "strict" for end in ends):
                same = bond.GetStereo() in SAME
                together = same ^ (refs[0] != ends[0]["senior"]) ^ (refs[1] != ends[1]["senior"])
                letter = "Z" if together else "E"
                out.SetProp("_CIPCode", letter)
                report.update(status="certified_1a", descriptor=letter)
            else:
                report["status"] = "stock_tie" if any(e["status"] == "tie" for e in ends) else "stock_budget"
        reports.append(report)
    return output, reports


def from_smiles(text):
    """Preserve paired slash specifications until the independent CIP pass."""
    params = Chem.SmilesParserParams()
    params.sanitize = False
    params.removeHs = False
    params.parseName = False
    mol = Chem.MolFromSmiles(text, params)
    if mol is None:
        raise ValueError("invalid SMILES")
    Chem.SanitizeMol(mol)
    Chem.SetBondStereoFromDirections(mol)
    _check_directions(mol)
    return mol


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    parser.add_argument("--max-occurrences", type=int, default=100_000)
    args = parser.parse_args()
    try:
        _, rows = assign(from_smiles(args.smiles), max_occurrences=args.max_occurrences)
    except (ValueError, RuntimeError) as exc:
        parser.exit(2, str(exc) + "\n")
    print(json.dumps({"rdkit": rdBase.rdkitVersion, "bonds": rows}))
