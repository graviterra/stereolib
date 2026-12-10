import com.simolecule.centres.Digraph;
import com.simolecule.centres.Edge;
import com.simolecule.centres.Node;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rule1b;
import com.simolecule.centres.rules.Rule2;
import com.simolecule.centres.rules.Rules;

/** Independent fresh-root comparisons for the shared-carbon-13 examples. */
public final class SharedIsotopePriorities {
    static final class Graph extends CentresProbe {
        final int w = atom(6), u = atom(6), v = atom(6), x = atom(6), y = atom(6);
        final int massMask;

        Graph(int mask, boolean alkene) {
            super("shared isotope");
            massMask = mask;
            bond(w, u, 1);
            bond(w, v, 1);
            int halogenParent = w;
            if (alkene) {
                halogenParent = atom(6);
                bond(w, halogenParent, 2);
            }
            bond(halogenParent, atom(9), 1);
            bond(halogenParent, atom(17), 1);
        }

        int atom(int z) {
            elements.add(z);
            return elements.size() - 1;
        }

        void bond(int a, int b, int order) {
            edges.add(new int[]{a, b, order});
        }

        void path(int start, int end, int element, int spacers) {
            int tip = atom(element);
            bond(start, tip, 1);
            for (int i = 0; i < spacers; i++) {
                int next = atom(6);
                bond(tip, next, 1);
                tip = next;
            }
            bond(tip, end, 1);
        }

        void addHydrogens() {
            int heavy = elements.size();
            for (int i = 0; i < heavy; i++) {
                int valence = switch (elements.get(i)) {
                    case 6 -> 4;
                    case 8 -> 2;
                    case 9, 17 -> 1;
                    default -> throw new AssertionError("unexpected element");
                };
                for (int bond : getBonds(i)) valence -= getBondOrder(bond);
                if (valence < 0) throw new AssertionError("invalid valence");
                for (int j = 0; j < valence; j++) bond(i, atom(1), 1);
            }
        }

        @Override public int getBondOrder(Integer edge) { return edges.get(edge)[2]; }
        @Override public int getMassNum(Integer atom) {
            return (atom == x && (massMask & 1) != 0) ||
                   (atom == y && (massMask & 2) != 0) ? 13 : 0;
        }
    }

    static Edge<Integer,Integer> arm(Node<Integer,Integer> root, int atom) {
        return root.getOutEdges().stream().filter(e -> e.getEnd().getAtom() == atom)
                .findFirst().orElseThrow();
    }

    @SuppressWarnings("unchecked")
    static int compare(Graph graph, boolean includeMass) {
        var root = new Digraph<Integer,Integer>(graph).init(graph.w);
        var rules = new Rules<>(new Rule1a<>(graph), new Rule1b<>(graph));
        if (includeMass) rules.add(new Rule2<>(graph));
        return Integer.signum(rules.compare(arm(root, graph.u), arm(root, graph.v)));
    }

    public static void main(String[] args) {
        int count = 0;
        for (boolean alkene : new boolean[]{false, true}) {
            // g = -1 selects the all-carbon cage. Nonnegative g selects a diether.
            for (int g : new int[]{-1, 0, 1, 2, 4}) {
                for (int mask = 0; mask < 4; mask++) {
                    Graph graph = new Graph(mask, alkene);
                    if (g < 0) {
                        for (int k = 0; k < 2; k++) {
                            graph.path(graph.u, graph.x, 6, 0);
                            graph.path(graph.v, graph.y, 6, 0);
                        }
                        graph.path(graph.u, graph.y, 6, 0);
                        graph.path(graph.v, graph.x, 6, 0);
                    } else {
                        graph.path(graph.u, graph.x, 8, g);
                        graph.path(graph.v, graph.y, 8, g);
                        graph.path(graph.u, graph.y, 6, g);
                        graph.path(graph.v, graph.x, 6, g);
                    }
                    graph.addHydrogens();
                    int expected = (mask == 1 ? 1 : mask == 2 ? -1 : 0) * (g < 0 ? -1 : 1);
                    int before = compare(graph, false), after = compare(graph, true);
                    if (before != 0 || after != expected)
                        throw new AssertionError("alkene=" + alkene + " g=" + g +
                                " mask=" + mask + " signs=" + before + "," + after);
                    count++;
                }
            }
        }
        System.out.println("Stock Centres 1.0: " + count +
                " physical U/V pairs checked before and after Rule 2 (two focus types).");
    }
}
