import com.simolecule.centres.Descriptor;
import com.simolecule.centres.Digraph;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rules;

/**
 * Two-ended Rule 1a controls on 1,2-dialkylcycloalkenes, using stock Centres 1.0.
 * From this directory, with CP containing Centres core and its Guava dependency:
 * javac -cp "$CP" -d "$OUT" CentresProbe.java TwoEndedAlkeneReturn.java
 * java -cp "$OUT:$CP" TwoEndedAlkeneReturn
 * Columns of each policy word use masks 00/10/01/11 and together ring carriers.
 */
public final class TwoEndedAlkeneReturn extends CentresProbe {
    private final int[] ringCarriers;
    private final int[] pendants;

    TwoEndedAlkeneReturn(int ring, String mask) {
        super("dialkylcycloalkene");
        int[] lengths = {ring - 1, ring};
        ringCarriers = new int[]{ring - 1, 2};
        pendants = new int[]{ring, ring + lengths[0]};
        int carbons = ring + lengths[0] + lengths[1];
        for (int i = 0; i < carbons; i++) elements.add(6);
        for (int i = 0; i < ring; i++) edges.add(new int[]{i, (i + 1) % ring, i == 0 ? 2 : 1});
        for (int end = 0; end < 2; end++) {
            int prev = end;
            for (int j = 0; j < lengths[end]; j++) {
                int next = pendants[end] + j;
                edges.add(new int[]{prev, next, 1});
                prev = next;
            }
            if (mask.charAt(end) == '1') {
                addLeaf(pendants[end], 9);
                addLeaf(pendants[end], 9);
            }
        }
        for (int i = 0; i < carbons; i++) {
            int used = 0;
            for (int edge : getBonds(i)) used += getBondOrder(edge);
            for (int j = used; j < 4; j++) addLeaf(i, 1);
        }
    }

    private void addLeaf(int parent, int z) {
        edges.add(new int[]{parent, elements.size(), 1});
        elements.add(z);
    }

    @Override public int getBondOrder(Integer edge) { return edges.get(edge)[2]; }

    private boolean ringWins(int end, boolean entered) {
        var graph = new Digraph<Integer, Integer>(this);
        var root = graph.init(entered ? 1 - end : end);
        if (entered) {
            root = root.getEdges(end).get(0).getOther(root);
            graph.changeRoot(root);
        }
        int order = new Rule1a<Integer, Integer>(this).recursiveCompare(
                root.getEdges(ringCarriers[end]).get(0), root.getEdges(pendants[end]).get(0));
        if (order == 0) throw new AssertionError("unresolved ligand order");
        return order > 0;
    }

    private String label(int first, boolean together) {
        int second = 1 - first;
        var bond = new Sp2Bond<Integer, Integer>(0, new Integer[]{first, second},
                new Integer[]{ringCarriers[first], ringCarriers[second]},
                together ? Sp2Bond.TOGETHER : Sp2Bond.OPPOSITE);
        bond.setDigraph(new Digraph<>(this));
        Descriptor label = bond.label(new Rules<>(new Rule1a<>(this)));
        return label.toString();
    }

    public static void main(String[] args) {
        String[] masks = {"00", "10", "01", "11"};
        String[] words = {"ZEEZ", "EZEZ", "EEZZ", "ZZZZ"};
        System.out.println("ring mask fresh0 entered0 fresh1 entered1 FF FI IF II together opposite");
        for (int r = 3; r <= 10; r++) {
            for (int i = 0; i < masks.length; i++) {
                var mol = new TwoEndedAlkeneReturn(r, masks[i]);
                StringBuilder row = new StringBuilder(r + " " + masks[i]);
                boolean[][] ranks = new boolean[2][2];
                for (int end = 0; end < 2; end++) {
                    for (int entered = 0; entered < 2; entered++) {
                        ranks[end][entered] = mol.ringWins(end, entered == 1);
                        boolean expectedRing = entered == 0 && masks[i].charAt(end) == '0';
                        if (ranks[end][entered] != expectedRing)
                            throw new AssertionError("unexpected individual winner: " + row);
                        row.append(ranks[end][entered] ? " ring" : " pendant");
                    }
                }
                for (int p = 0; p < 4; p++) {
                    char predicted = ranks[0][p / 2] == ranks[1][p % 2] ? 'Z' : 'E';
                    if (predicted != words[p].charAt(i)) throw new AssertionError(row);
                    row.append(' ').append(predicted);
                }
                for (boolean together : new boolean[]{true, false}) {
                    row.append(' ');
                    for (int first = 0; first < 2; first++) {
                        char expected = words[first + 1].charAt(i);
                        if (!together) expected = expected == 'E' ? 'Z' : 'E';
                        String actual = mol.label(first, together);
                        if (!actual.equals(String.valueOf(expected))) throw new AssertionError(row);
                        row.append(actual);
                    }
                }
                System.out.println(row);
            }
        }
    }
}
