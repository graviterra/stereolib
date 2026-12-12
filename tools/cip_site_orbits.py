"""Audit RDKit CIP outputs under exact symmetries of a signed connection table.

Accepts the neutral, localized ordinary alkene/tetrahedral domain of
alkene_pairing_action. Atom maps, coordinates and calculated CIP labels
are not symmetry constraints. Unspecified stereochemistry places no frame
constraint. All specified frames are retained during the symmetry search.
Indices are zero-based. Witness images include the H added by Chem.AddHs.

With --winner-bond INDEX, retain the physical pairing of this specified C=C
and enumerate ordered pairs of winning ligand slots fixed by every witnessed
symmetry stabilizing the bond. The listed ordinary E/Z letters are conditional
on strict, symmetry-respecting ligand priorities. Even a complete symmetry
search does not establish a strict CIP ranking. An empty list rules out a
symmetry-compatible strict pair. An incomplete search gives an outer bound.
"""

import argparse
from collections import Counter
from itertools import combinations, product
import json

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

from alkene_pairing_action import _Graph, _search, analyze_pairing


def _validate(mol, max_states):
    if type(max_states) is not int or max_states < 0:
        raise ValueError("max_states must be a nonnegative integer")
    if mol is None:
        raise ValueError("Expected a signed connection table")
    if (Chem.GetMolSubstanceGroups(mol) or mol.HasProp("_molLinkNodes")
            or any(a.HasQuery() for a in mol.GetAtoms())
            or any(b.HasQuery() or b.HasProp("_MolFileBondEndPts")
                   or b.HasProp("_MolFileBondAttach") for b in mol.GetBonds())):
        raise ValueError("Substance groups, queries and variable connections are unsupported")


def winner_constraints(mol, bond_index, *, max_states=100_000):
    """Bound ordinary E/Z by automorphisms fixing a specified bond as an unordered pair.

    Each candidate chooses one winning port at each end. Its image must give
    the same choice at each target end, also when the ends exchange. Remaining
    candidates pass this necessity test only. Slots and reference atoms use
    the returned axis order; atom numbers refer to the hydrogen-complete graph.
    """
    _validate(mol, max_states)
    if type(bond_index) is not int or not 0 <= bond_index < mol.GetNumBonds():
        raise ValueError("winner_bond must be a valid zero-based bond index")
    bond = mol.GetBondWithIdx(bond_index)
    if bond.GetStereo() not in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS,
                                Chem.BondStereo.STEREOZ, Chem.BondStereo.STEREOE):
        raise ValueError("winner_bond requires an explicitly configured ordinary carbon double bond")
    # The action finder temporarily omits the focus orientation. Validate the
    # input and replay surviving witnesses on the original, fully signed graph.
    graph = _Graph(mol, None, keep_all_frames=True)
    pairing = analyze_pairing(mol, bond_index, max_states=max_states)
    frame = graph.alkenes[pairing.axis]
    if frame.ends != pairing.axis or frame.ports != pairing.ports:
        raise RuntimeError("Focus registration differs between the two signed graphs")
    candidates = list(product(range(2), repeat=2))
    actions = []
    for action in pairing.actions:
        if action.exchanges_pairings:
            continue
        row = {"swap_ends": action.swap_ends, "flip_left": action.flip_left,
               "flip_right": action.flip_right, "status": action.status}
        actions.append(row)
        if action.status != "witness":
            continue
        flips = (action.flip_left, action.flip_right)
        image = action.image
        if not graph.verifies({}, image):
            raise RuntimeError("Winner witness does not preserve the signed graph")
        for s in range(2):
            target = s ^ action.swap_ends
            if (image[pairing.axis[s]] != pairing.axis[target]
                    or any(image[port] != pairing.ports[target][j ^ flips[s]]
                           for j, port in enumerate(pairing.ports[s]))):
                raise RuntimeError("Winner witness does not realize its port action")
        row["atom_image"] = image
        candidates = [choice for choice in candidates
                      if all(choice[s ^ action.swap_ends] == (choice[s] ^ flips[s]) for s in range(2))]
    winners = []
    for choice in candidates:
        atoms = tuple(pair[i] for pair, i in zip(pairing.ports, choice, strict=True))
        winners.append({"slots": choice, "atoms": atoms, "descriptor": "Z" if frame.same_for(atoms) else "E"})
    return {"rdkit": rdBase.rdkitVersion, "bond": bond_index, "axis": pairing.axis,
            "ports": pairing.ports, "reference_atoms": frame.references, "same_side": frame.same,
            "complete": all(a["status"] != "unknown" for a in actions),
            "conditional_on_strict_transport_respecting_priorities": True,
            "winner_candidates": winners, "possible_descriptors": sorted({w["descriptor"] for w in winners}),
            "stabilizer_actions": actions, "states_used": pairing.states}


def audit(mol, *, max_states=100_000, winner_bond=None):
    if winner_bond is not None:
        return winner_constraints(mol, winner_bond, max_states=max_states)
    _validate(mol, max_states)
    graph = _Graph(mol, None, keep_all_frames=True)
    labelled = Chem.Mol(mol)
    for obj in (*labelled.GetAtoms(), *labelled.GetBonds()):
        if obj.HasProp("_CIPCode"):
            obj.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(labelled)
    sites = {(i,): labelled.GetAtomWithIdx(i) for i in graph.tetra}
    for u, v in graph.alkenes:
        if u < v:
            sites[u, v] = labelled.GetBondBetweenAtoms(u, v)
    labels = {s: obj.GetProp("_CIPCode") if obj.HasProp("_CIPCode") else None
              for s, obj in sites.items()}

    # A verified exchange joins two orbits-in-progress; exclusions never
    # merge sites. An unfinished search contributes no equivalence claim.
    roots = {s: s for s in sites}

    def root(s):
        while roots[s] != s:
            s = roots[s]
        return s

    witnesses = []
    unknown_pairs = []
    used = 0
    for a, b in combinations(sorted(sites), 2):
        if len(a) != len(b) or root(a) == root(b):
            continue
        unknown = False
        for target in (b, b[::-1]) if len(b) == 2 else (b,):
            pins = dict(zip(a, target, strict=True))
            status, image, states = _search(graph, pins, max_states-used)
            used += states
            if status == "witness":
                if not graph.verifies(pins, image):
                    raise RuntimeError("Invalid signed-graph witness")
                roots[root(b)] = root(a)
                witnesses.append({"from": a, "to": target, "atom_image": image})
                break
            unknown |= status == "unknown"
        else:
            if unknown:
                unknown_pairs.append((a, b))
    unknown_pairs = [(a, b) for a, b in unknown_pairs if root(a) != root(b)]
    classes = {}
    for s in sorted(sites):
        classes.setdefault(root(s), []).append(s)
    rows = []
    minimum = 0
    for members in classes.values():
        readings = [labels[s] for s in members]
        changes = len(members)-max(Counter(readings).values())
        minimum += changes
        rows.append({"sites": members, "labels": readings, "changes": changes})
    return {"rdkit": rdBase.rdkitVersion,
            "legacy_stereo_perception": Chem.GetUseLegacyStereoPerception(),
            "allow_nontetrahedral_chirality": Chem.GetAllowNontetrahedralChirality(),
            "complete": not unknown_pairs,
            "minimum_changes_lower_bound": minimum, "orbits_found": rows,
            "unresolved_pairs": unknown_pairs, "states_used": used, "witnesses": witnesses}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("smiles")
    p.add_argument("--max-states", type=int, default=100_000)
    p.add_argument("--winner-bond", type=int, metavar="INDEX",
                   help="bound strict ordinary E/Z at this zero-based configured bond index")
    args = p.parse_args()
    try:
        if not Chem.GetAllowNontetrahedralChirality():
            raise ValueError("SMILES input requires recognition of non-tetrahedral stereo")
        params = Chem.SmilesParserParams()
        params.parseName = False
        result = audit(Chem.MolFromSmiles(args.smiles, params), max_states=args.max_states,
                       winner_bond=args.winner_bond)
    except ValueError as exc:
        p.error(str(exc))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
