import com.simolecule.centres.Descriptor;
import com.simolecule.centres.Digraph;
import com.simolecule.centres.Edge;
import com.simolecule.centres.Labeller;
import com.simolecule.centres.Node;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rules;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/** Trace stock Centres 1.0 on CH2 bridges of unequal length between two alkene carbons. */
public final class UnequalBridgeRootTrace {
    private static final class Bridges extends CentresProbe {
        final int[] longer, shorter;
        final boolean sharedCarbon13;
        final Map<String, Object> focusLabels = new HashMap<>();

        Bridges(int a, int b, boolean sharedCarbon13) {
            super("[" + a + "." + b + ".0]" + (sharedCarbon13 ? "-shared-13C" : ""));
            if (a <= b || b < 1 || (sharedCarbon13 && b != 1))
                throw new IllegalArgumentException("Expected unequal positive bridge lengths");
            this.sharedCarbon13 = sharedCarbon13;
            elements.add(6);
            elements.add(6);
            edges.add(new int[]{0, 1}); // The focus is bond zero, the only double bond.
            longer = addBridge(a);
            shorter = addBridge(b);
            for (int atom = 2; atom < a + b + 2; atom++) {
                for (int i = 0; i < 2; i++) {
                    edges.add(new int[]{atom, elements.size()});
                    elements.add(1);
                }
            }
        }

        private int[] addBridge(int length) {
            int[] path = new int[length];
            int previous = 0;
            for (int k = 0; k < length; k++) {
                path[k] = elements.size();
                elements.add(6);
                edges.add(new int[]{previous, path[k]});
                previous = path[k];
            }
            edges.add(new int[]{previous, 1});
            return path;
        }

        @Override public int getBondOrder(Integer bond) { return bond == 0 ? 2 : 1; }
        @Override public int getMassNum(Integer atom) {
            return sharedCarbon13 && atom == shorter[0] ? 13 : 0;
        }
        @Override public void setBondProp(Integer bond, String key, Object value) {
            if (bond != 0) throw new AssertionError("Unexpected focus bond");
            focusLabels.put(key, value);
        }
        @Override @SuppressWarnings("unchecked")
        public <V> V getBondProp(Integer bond, String key) { return (V) focusLabels.get(key); }
    }

    private static int along(int[] path, int start, int k) {
        if (k == path.length) return 1 - start;
        return path[start == 0 ? k : path.length - 1 - k];
    }

    private static Edge<Integer, Integer> edgeTo(Node<Integer, Integer> node, int atom) {
        return node.getOutEdges().stream().filter(e -> e.getEnd().getAtom().equals(atom))
                .findFirst().orElseThrow();
    }

    private static void endpoint(Bridges mol, Node<Integer, Integer> root, boolean inherited) {
        int start = root.getAtom();
        var ports = new ArrayList<Edge<Integer, Integer>>();
        for (int[] path : new int[][]{mol.longer, mol.shorter}) {
            var node = root;
            ports.add(edgeTo(root, along(path, start, 0)));
            // Follow the branch until the shorter bridge reaches the other hub.
            for (int k = 0; k <= mol.shorter.length; k++)
                node = edgeTo(node, along(path, start, k)).getEnd();
            var row = node.getOutEdges().stream().map(e -> e.getEnd().getAtomicNumNumerator())
                    .sorted(Comparator.reverseOrder()).toList();
            boolean shortArm = path == mol.shorter;
            List<Integer> expected = shortArm ? (inherited ? List.of() : List.of(6, 6, 6)) : List.of(6, 1, 1);
            if (!row.equals(expected) || node.isDuplicate() != (shortArm && inherited))
                throw new AssertionError(mol.name + " unexpected first unequal row " + row);
            System.out.printf("\t%s", row);
        }
        var priority = new Rules<>(new Rule1a<>(mol)).sort(root, ports);
        var expectedPath = inherited ? mol.longer : mol.shorter;
        if (!priority.isUnique() || ports.get(0).getEnd().getAtom() != along(expectedPath, start, 0))
            throw new AssertionError(mol.name + " unexpected stock senior carrier");
        System.out.println("\t" + (inherited ? "long" : "short") + "\t-\t-\t-");
    }

    private static void run(Bridges mol, int start) {
        int end = 1 - start;
        var shared = new Digraph<Integer, Integer>(mol, start);
        var first = shared.getRoot();
        var second = edgeTo(first, end).getEnd();
        String prefix = mol.name + "\t" + (mol.shorter.length + 2) + "\t" + start + "\t";
        System.out.print(prefix + "fresh-" + start);
        endpoint(mol, first, false);
        shared.changeRoot(second);
        System.out.print(prefix + "inherited-" + end);
        endpoint(mol, second, true);
        System.out.print(prefix + "fresh-" + end);
        endpoint(mol, new Digraph<Integer, Integer>(mol, end).getRoot(), false);
        for (int cfg : new int[]{Sp2Bond.TOGETHER, Sp2Bond.OPPOSITE}) {
            var refs = new Integer[]{along(mol.longer, start, 0), along(mol.longer, end, 0)};
            var unit = new Sp2Bond<>(0, new Integer[]{start, end}, refs, cfg);
            unit.setDigraph(new Digraph<>(mol));
            Descriptor rule1a = unit.label(new Rules<>(new Rule1a<>(mol)));
            mol.focusLabels.clear();
            new Labeller<Integer, Integer>().label(mol, List.of(unit));
            Descriptor full = mol.getBondProp(0, CentresProbe.CIP_LABEL_KEY);
            boolean same = cfg == Sp2Bond.TOGETHER;
            if (full != rule1a || full != (same ? Descriptor.E : Descriptor.Z))
                throw new AssertionError(mol.name + " unexpected stock label " + full);
            System.out.printf("%s%slong-bridge-carriers\t-\t-\t-\t%s\t%s\t%s%n",
                    prefix, same ? "same-" : "opposite-", rule1a, full, same ? "Z" : "E");
        }
    }

    public static void main(String[] args) {
        System.out.println("scaffold\tsphere\tfirst-focus\tstage\tlong-row\tshort-row\tsenior"
                + "\tstock-rule1a\tstock-full\tfresh-pair");
        for (var mol : List.of(new Bridges(2, 1, true), new Bridges(7, 6, false),
                new Bridges(10, 8, false), new Bridges(22, 10, false))) {
            run(mol, 0);
            run(mol, 1);
        }
    }
}
