"""Compare Python with raw BaseMol and actual Node labels in the pinned Centres 1.0 jar."""
import argparse
import csv
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from neutral_mancude import atom_fractions, effective_copy_labels, spectator_sensitive_copies
from check_bond_order_fibres import ring
from alkene_rule1a_reporter import compare_carriers


JAR_SHA = "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd"
PROBE = """
import com.simolecule.centres.*;
import com.simolecule.centres.rules.Rule1a;
import org.openscience.cdk.graph.Cycles;
import org.openscience.cdk.interfaces.*;
import org.openscience.cdk.silent.SilentChemObjectBuilder;
import org.openscience.cdk.smiles.SmilesParser;
import java.util.*;

class ReadCopies {
    static void capture(CdkMol mol, Node<IAtom,IBond> node, Map<Integer,String> rows) {
        var copies = new ArrayList<String>();
        for (var edge : node.getOutEdges()) {
            var child = edge.getEnd();
            if (child.isSet(Node.BOND_DUPLICATE))
                copies.add(mol.getAtomIdx(child.getAtom()) + ":" + child.getAtomicNumNumerator() +
                           "/" + child.getAtomicNumDenominator());
        }
        Collections.sort(copies);
        var value = String.join(",", copies);
        var prev = rows.put(mol.getAtomIdx(node.getAtom()), value);
        if (prev != null && !prev.equals(value))
            throw new AssertionError("inconsistent emitted copy row");
    }

    public static void main(String[] args) throws Exception {
        var parser = new SmilesParser(SilentChemObjectBuilder.getInstance());
        for (String spec : args) {
            String[] fields = spec.split(" ");
            String smiles = fields[0];
            var graph = parser.parseSmiles(smiles);
            Cycles.markRingAtomsAndBonds(graph);
            var m = new CdkMol(graph);
            var rows = new HashMap<Integer,String>();
            for (IAtom root : graph.atoms()) {
                var g = new Digraph<IAtom,IBond>(m, root);
                for (var edge : g.getRoot().getOutEdges()) {
                    var near = edge.getEnd();
                    if (near.isDuplicate() || near.getAtom() == null) continue;
                    // Stock suppresses copies pointing back along a multiple bond
                    // to the fresh root. Compare only unrestricted emitting rows.
                    if (m.getBondOrder(edge.getBond()) == 1) capture(m, near, rows);
                    for (var next : near.getOutEdges()) {
                        var far = next.getEnd();
                        if (!far.isDuplicate() && far.getAtom() != null) capture(m, far, rows);
                    }
                }
            }
            for (int i = 0; i < m.getNumAtoms(); ++i) {
                var frac = m.getFractionalAtomicNum(m.getAtom(i));
                System.out.println(smiles + "\\t" + i + "\\t" + frac.getNum() + "/" +
                                   frac.getDen() + "\\t" + rows.getOrDefault(i, "?"));
            }
            if (fields.length > 1) {
                int focus = Integer.parseInt(fields[1]), a = Integer.parseInt(fields[2]);
                int b = Integer.parseInt(fields[3]), axis = Integer.parseInt(fields[4]);
                var root = new Digraph<>(m, m.getAtom(focus)).getRoot();
                var rule = new Rule1a<>(m);
                int sign = rule.recursiveCompare(root.getEdges(m.getAtom(a)).get(0),
                                                 root.getEdges(m.getAtom(b)).get(0));
                int reverse = rule.recursiveCompare(root.getEdges(m.getAtom(b)).get(0),
                                                    root.getEdges(m.getAtom(a)).get(0));
                if (Integer.signum(sign) != -Integer.signum(reverse))
                    throw new AssertionError("ligand presentation changed the winner");
                String letter = "-";
                if (axis >= 0) {
                    CdkLabeller.label(graph);
                    var bond = graph.getBond(graph.getAtom(axis), graph.getAtom(focus));
                    letter = String.valueOf((Object)bond.getProperty(BaseMol.CIP_LABEL_KEY));
                }
                System.out.println("decision\\t" + smiles + "\\t" + Integer.signum(sign) + "\\t" + letter);
            }
        }
    }
}
"""


def spectator_queries():
    arm = "C1=CC(=O)C=CC1=O"
    other = "C(=C(O)N)C"
    frame = f"FC({arm})({other})"
    queries = {}
    metadata = {}
    for spectator, group, sign in (("Cl", "chloride", 1), ("Cl.n1ccccc1", "free pyridine", -1),
                                   ("c2ccccn2", "2-pyridyl", -1),
                                   ("Cc2ccccn2", "2-pyridylmethyl", -1),
                                   ("C" * 8 + "c2ccccn2", "8-(2-pyridyl)octyl", -1)):
        queries[frame + spectator] = (1, 2, 10, -1, sign, "-")
        metadata[frame + spectator] = (group, "tetrahedral frame", "forward")
    cases = (
        ("", "", 0, "methyl", 1),
        ("", ".n1ccccc1", 0, "free pyridine", -1),
        ("", ".c1ccccc1", 0, "free benzene", 1),
        ("", ".CN", 0, "free methylamine", 1),
        ("c1ccccc1", "", 6, "benzyl", 1),
        ("N", "", 1, "aminomethyl", 1),
        ("n1ccccc1", "", 6, "2-pyridylmethyl", -1),
        ("n1ccccc1" + "C" * 8, "", 14, "9-(2-pyridyl)nonyl", -1),
    )
    for prefix, suffix, shift, group, sign in cases:
        for slash, ordinary in (("/", "E"), ("\\", "Z")):
            source = prefix + f"C/C=C({slash}{arm}){other}"
            indices = tuple(i + shift for i in (2, 3, 11, 1))
            letter = ordinary if sign > 0 else {"E": "Z", "Z": "E"}[ordinary]
            # Serialize again starting on the quinone side, keeping track of
            # the original nuclei even where the double bond changes direction.
            mol = Chem.MolFromSmiles(source)
            backward = Chem.MolToSmiles(mol, rootedAtAtom=indices[1], canonical=False)
            atom_order = json.loads(mol.GetProp("_smilesAtomOutputOrder"))
            mapped = tuple(atom_order.index(i) for i in indices)
            for label, form, ids in (("forward", source, indices), ("quinone first", backward, mapped)):
                queries[form + suffix] = (*ids, sign, letter)
                metadata[form + suffix] = (group, ordinary, label)
    return queries, metadata


def check(jar, java, table):
    if sha256(jar.read_bytes()).hexdigest() != JAR_SHA:
        raise ValueError("Expected the pinned Centres 1.0 executable jar")
    cases = [
        "N#CCC=N", "C=C=C=C", "CC(=O)N", "C1=CC=CC=CC=C1", "N1=CC=CC=CC=C1",
        "O=C1C=CC=N1", "CN=C1C=CC=N1", "C1CCC(=N)CC1", "N1=CCC=CC=C1",
        "c1ccncc1", "n1cncnc1", "c1c[nH]cc1", "c1nc2ccccc2nc1",
        "n1ccccc1-c1ccccn1", "n1ccccc1.C1=CC=CC=CC=C1", "Clc1ncccc1F",
        "Fc1ccc2ncccc2c1", "O=C1CC(=O)CC1", "C12CCC1CN=2", "O=C1OCC=C1",
        "O=C1CCCCC1.n1ccccc1",
        "O=C1C=CC(=O)C=C1", "O=C1C=CC(=O)C=C1.n1ccccc1",
    ]
    for n in (1, 2, 4, 5, 6, 7):
        for phase in (0, 1):
            cases.append(Chem.MolToSmiles(ring(8, phase, (0, 3), nitrogen=n),
                                         canonical=False, kekuleSmiles=True))
    sensitivity = {"O=C1C=CC(=O)C=C1": 2, "CN=C1C=CC(=NC)C=C1": 2,
                   "O=C1C=CC(=NC)C=C1": 2, "O=C1CCCCC1": 0, "c1ccccc1": 0,
                   "C1CCCCC1": 0, "n1ccccc1": 0, "O=C1C=CC(=O)C=C1.n1ccccc1": 0,
                   "O=C1C=CC(=O)C=C1.c1cc[nH]c1": 2}
    for s in sensitivity:
        cases.extend((s, s + ".n1ccccc1"))
    cases = list(dict.fromkeys(cases))
    queries, metadata = spectator_queries()
    specs = cases + [s + " " + " ".join(map(str, q[:4])) for s, q in queries.items()]
    with TemporaryDirectory() as tmp:
        probe = Path(tmp) / "ReadCopies.java"
        probe.write_text(PROBE)
        result = subprocess.run([java, "-cp", str(jar.resolve()), str(probe), *specs],
                                check=True, stdout=subprocess.PIPE, text=True)
    molecules = {s: Chem.MolFromSmiles(s) for s in [*cases, *queries]}
    raw = {s: atom_fractions(m) for s, m in molecules.items()}
    effective = {s: effective_copy_labels(m) for s, m in molecules.items()}
    observed = set()
    stock_rows = {}
    decisions = {}
    copies = 0
    for line in result.stdout.splitlines():
        if line.startswith("decision\t"):
            _, smiles, sign, letter = line.split("\t")
            decisions[smiles] = (int(sign), letter)
            continue
        smiles, index, fraction, row = line.split("\t")
        i = int(index)
        observed.add((smiles, i))
        pair = tuple(map(int, fraction.split("/")))
        assert raw[smiles][i] == pair, (smiles, i, raw[smiles][i], pair)
        if row != "?":
            directed = tuple(token.split(":") for token in row.split(",") if token)
            stock_rows[smiles, i] = tuple((int(j), Fraction(q)) for j, q in directed)
            labels = tuple(sorted(q for _, q in stock_rows[smiles, i]))
            assert effective[smiles][i] == labels, (smiles, i, effective[smiles][i], labels)
            copies += len(labels)
    assert observed == {(s, i) for s, m in molecules.items() for i in range(m.GetNumAtoms())}
    assert decisions == {s: q[4:] for s, q in queries.items()}, decisions
    rows = []
    for s, (root, a, b, axis, sign, stock_letter) in queries.items():
        m = molecules[s]
        group, ordinary, serialization = metadata[s]
        for localized in (False, True):
            expected = a if localized or sign > 0 else b
            for order in ((a, b), (b, a)):
                result = compare_carriers(m, root, order, localized=localized)
                assert (result.sphere, result.senior) == (3, expected)
        rdkit = "-"
        if axis >= 0:
            rdCIPLabeler.AssignCIPLabels(m)
            rdkit = m.GetBondBetweenAtoms(root, axis).GetProp("_CIPCode")
            assert rdkit == ordinary, (s, rdkit, ordinary)
        rows.append((group, ordinary, serialization, s, root, a, b, 3,
                     a if sign > 0 else b, a, stock_letter, rdkit))
    # A remote N activates preprocessing. The isolated carbonyl carbon is
    # retained with literal 0/0; its observable bond copy falls back to oxygen.
    split = "O=C1CCCCC1.n1ccccc1"
    assert raw[split][1] == (0, 0) and effective[split][1] == (Fraction(8),)
    for s, count in sensitivity.items():
        m = molecules[s]
        changed = []
        for i in range(m.GetNumAtoms()):
            original = stock_rows[s, i]
            activated = stock_rows[s + ".n1ccccc1", i]
            for (j, old), (k, new) in zip(original, activated, strict=True):
                assert j == k
                if old != new:
                    assert old in (7, 8) and new == 6
                    changed.append((i, j))
        assert len(changed) == count
        assert spectator_sensitive_copies(m) == tuple(sorted(changed))
    for s, m in molecules.items():
        n = m.GetNumAtoms()
        explicit = Chem.AddHs(m)
        assert atom_fractions(explicit)[:n] == raw[s]
        assert effective_copy_labels(explicit)[:n] == effective[s]
    for s in ("[NH4+]", "[CH3]", "C[SiH3]", "C~O"):
        try:
            effective_copy_labels(Chem.MolFromSmiles(s))
        except ValueError:
            continue
        raise AssertionError(f"Unsupported input admitted: {s}")
    print(f"{len(molecules)} connection tables, {len(observed)} raw fractions, "
          f"{copies} emitted multiple-bond duplicate labels, {len(decisions)} stock comparisons, "
          f"{len(sensitivity)} spectator-sensitivity controls")
    if table:
        with table.open("w") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(("spectator", "baseline_geometry", "serialization", "smiles", "root",
                             "quinone_port", "amino_enol_port", "first_sphere", "stock_senior",
                             "localized_senior", "stock_alkene", "rdkit_alkene"))
            writer.writerows(rows)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("jar", type=Path)
    ap.add_argument("--java", default="java", help="source-capable JDK java executable")
    ap.add_argument("--table", type=Path, help="write the checked spectator comparisons as TSV")
    args = ap.parse_args()
    check(args.jar, args.java, args.table)
