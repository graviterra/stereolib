"""Score a fresh-Rule-1a overlay against the published Hanson et al. CIP suite.

Run validation/fetch-suite.sh if validation/compounds.smi is absent. SMILES
atom indices include explicit hydrogens. The 2018 authors supply the expected
letters on both alkene atoms. Every labelled direct C=C is scored, including
lowercase pseudoasymmetric assignments. The unmodified RDKit scorer serves
as the comparator, never as the external reference.
"""

import argparse
import sys
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from fresh_alkene_assignment import assign, from_smiles


SUITE_HASH = "df178635c00b6c41fad820d2609fc4ff18403c63dec4e5c3e1756a6db5858059"
CENTRES_HASH = "420a27aee2f11dc78a00ab35ef8f920dc4a79e9d66478453e6213ae27e82dbee"
REMOTE = {"VS188", "VS189", "VS190"}
LETTERS = {"E", "Z", "e", "z"}


def parse(smiles, retain_frames=True):
    parser = Chem.SmilesParserParams()
    parser.removeHs = False
    parser.sanitize = not retain_frames
    mol = Chem.MolFromSmiles(smiles, parser)
    assert mol is not None
    if retain_frames:
        # Preserve explicit slash geometry even when the legacy 2D potential-
        # stereo pass would erase it because the two arms need a remote descriptor.
        Chem.SanitizeMol(mol)
        Chem.SetBondStereoFromDirections(mol)
    return mol


def label(unit):
    return unit.GetProp("_CIPCode") if unit.HasProp("_CIPCode") else None


def stock(mol):
    result = Chem.Mol(mol)
    for unit in (*result.GetAtoms(), *result.GetBonds()):
        if unit.HasProp("_CIPCode"):
            unit.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(result)
    return result


def expected_axes(mol, labels):
    ends = {int(token[:-1]) - 1: token[-1] for token in labels.split() if token[-1] in LETTERS}
    result = {}
    for b in mol.GetBonds():
        i, j = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
        if b.GetBondType() != Chem.BondType.DOUBLE or i not in ends or j not in ends:
            continue
        if b.GetBeginAtom().GetAtomicNum() != 6 or b.GetEndAtom().GetAtomicNum() != 6:
            continue
        assert ends[i] == ends[j]
        assert all(sum(k.GetBondType() == Chem.BondType.DOUBLE for k in atom.GetBonds()) == 1
                   for atom in (b.GetBeginAtom(), b.GetEndAtom()))
        result[b.GetIdx()] = ends[i]
    return result


def verified_report(mol, wanted):
    baseline = stock(mol)
    fixed, reports = assign(mol)
    assert len(reports) == len(wanted)
    by_id = {r["bond"]: r for r in reports}
    assert set(by_id) == set(wanted)
    assert [label(a) for a in fixed.GetAtoms()] == [label(a) for a in baseline.GetAtoms()]
    for b in baseline.GetBonds():
        index = b.GetIdx()
        output = label(fixed.GetBondWithIdx(index))
        if index in wanted:
            row = by_id[index]
            assert (row["stock"], row["descriptor"]) == (label(b), output)
            assert row["status"] in {"certified_1a", "stock_budget", "stock_domain", "stock_tie"}
            assert row["status"] == "certified_1a" or label(b) == output
        else:
            assert label(b) == output
    return by_id


def score(rows, wanted):
    return {kind: sum(row[kind] == wanted[i] for i, row in rows.items())
            for kind in ("stock", "descriptor")}


def check(path):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == SUITE_HASH
    lines = raw.decode().splitlines()
    assert len(lines) == 300
    scopes, totals, cases, omissions, changes = Counter(), Counter(), {}, Counter(), []
    for line in lines:
        smiles, case, labels, *_ = line.split("\t")
        mol = from_smiles(smiles)
        independent = parse(smiles)
        assert [(b.GetStereo(), tuple(b.GetStereoAtoms())) for b in mol.GetBonds()] == [
            (b.GetStereo(), tuple(b.GetStereoAtoms())) for b in independent.GetBonds()
        ]
        wanted = expected_axes(mol, labels)
        rows = verified_report(mol, wanted)
        if not wanted:
            continue
        assert case not in cases
        cases[case] = rows
        default = parse(smiles, retain_frames=False)
        for i, letter in wanted.items():
            if default.GetBondWithIdx(i).GetStereo() == Chem.BondStereo.STEREONONE:
                omissions[case] += 1
            r = rows[i]
            scopes[letter, r["status"]] += 1
            if r["stock"] != r["descriptor"]:
                changes.append((case, i, r["stock"], r["descriptor"], letter))
        totals.update(score(rows, wanted))
        # Reverse the full atom table and match the output sites via their
        # two physical endpoints, independently of bond indices in the copy.
        perm = list(reversed(range(mol.GetNumAtoms())))
        changed = Chem.RenumberAtoms(mol, perm)
        new_ids = {i: changed.GetBondBetweenAtoms(perm[mol.GetBondWithIdx(i).GetBeginAtomIdx()],
                                                perm[mol.GetBondWithIdx(i).GetEndAtomIdx()]).GetIdx()
                   for i in wanted}
        reread = verified_report(changed, {new_ids[i]: v for i, v in wanted.items()})
        for i, j in new_ids.items():
            for field in ("stock", "descriptor", "status"):
                assert rows[i][field] == reread[j][field], (case, field)
        if case == "VS060":
            i, = wanted
            assert wanted[i] == "Z" and score(rows, {i: "E"}) == {"stock": 0, "descriptor": 0}
    by_letter = Counter()
    for (v, _), n in scopes.items():
        by_letter[v] += n
    assert len(cases) == 55 and by_letter == {"E": 53, "Z": 42, "e": 1, "z": 4}
    assert totals == {"stock": 100, "descriptor": 100} and not changes
    remote = Counter(r["status"] for case in REMOTE for r in cases[case].values())
    assert remote == {"stock_tie": 7}
    assert sum(n for (_, status), n in scopes.items() if status == "certified_1a") >= 77
    assert all(status == "stock_tie" for letter, status in scopes if letter.islower())
    assert omissions == {"VS188": 2, "VS189": 2, "VS190": 3, "VS214": 1,
                         "VS246": 1, "VS248": 1, "VS299": 2}
    print(f"Pinned 300-molecule Hanson suite, {len(cases)} molecules with {sum(by_letter.values())} "
          f"labelled C=C bonds. Correct: stock {totals['stock']}, final {totals['descriptor']}; "
          f"changed assignments: {len(changes)}. All other atom and bond CIP properties compared.")
    print(f"Reference letters and assignment provenance: {dict(sorted(scopes.items()))}")
    print(f"VS188–190 remote-alkene assignments: {dict(remote)}")
    print(f"Source frames lost by the default SMILES parser: {dict(omissions)}")


def centres_supplement(path):
    # The release uses a separate SMILES / comma-separated descriptors /
    # optional comment schema. The two Aux cis/trans molecules each have two
    # equivalent labels. The Rule 4c row has one C=C followed by tetrahedral labels.
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == CENTRES_HASH
    lines = raw.decode().splitlines()
    cases = [s for s in lines if s.endswith("Aux cis/trans")]
    cases.append(lines[lines.index("# Rule 4c") + 1])
    scopes = defaultdict(list)
    assert len(cases) == 3
    for s in cases:
        smiles, expected, *_ = s.split()
        mol = parse(smiles)
        values = [v for v in expected.split(",") if v in LETTERS]
        bonds = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
        assert len(values) == len(bonds) and len(set(values)) == 1
        wanted = {b.GetIdx(): values[0] for b in bonds}
        rows = verified_report(mol, wanted)
        assert score(rows, wanted) == {"stock": len(bonds), "descriptor": len(bonds)}
        scopes[expected].extend(r["status"] for r in rows.values())
    print(f"Separate Centres 1.0 supplement, 3 cases / 5 C=C, stock and final all correct: {dict(scopes)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", type=Path, default=ROOT / "validation/compounds.smi")
    parser.add_argument("--centres", type=Path, help="also score release-1.0 validate.smi")
    args = parser.parse_args()
    print(f"RDKit {rdBase.rdkitVersion}")
    check(args.suite)
    if args.centres:
        centres_supplement(args.centres)
