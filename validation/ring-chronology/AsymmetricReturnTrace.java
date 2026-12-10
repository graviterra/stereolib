import com.simolecule.centres.Digraph;
import com.simolecule.centres.Edge;
import com.simolecule.centres.Labeller;
import com.simolecule.centres.Node;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.rules.Rule1a;
import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.stream.Collectors;

/** Compare the stock single-digraph label with two fresh ligand comparisons on literal frames. */
public final class AsymmetricReturnTrace extends CentresProbe {
    private final List<Integer> masses = new ArrayList<>();
    private final Map<String,Object> focusLabels = new HashMap<>();

    private AsymmetricReturnTrace(String name) { super(name); }
    @Override public int getMassNum(Integer atom) { return masses.get(atom); }
    @Override public int getBondOrder(Integer bond) { return edges.get(bond)[2]; }
    @Override public void setBondProp(Integer bond, String key, Object value) {
        if (bond != 0) throw new AssertionError("unexpected labelled bond");
        focusLabels.put(key, value);
    }
    @Override @SuppressWarnings("unchecked")
    public <V> V getBondProp(Integer bond, String key) { return (V) focusLabels.get(key); }

    private static int[] tuple(String text) {
        return Arrays.stream(text.split(":")).mapToInt(Integer::parseInt).toArray();
    }

    private static Node<Integer,Integer> child(Node<Integer,Integer> node, int atom) {
        return node.getOutEdges().stream().map(Edge::getEnd).filter(n -> n.getAtom() == atom)
                .findFirst().orElseThrow();
    }

    private record Branch(Node<Integer,Integer> tip, String path) {
        Branch descend(Edge<Integer,Integer> edge) {
            var node = edge.getEnd();
            return new Branch(node, path + "-" + node.getAtom() + suffix(node));
        }
    }
    private record BranchPair(Branch marked, Branch unmarked) {}
    private record Decision(int sphere, String rows, boolean markedWins) {}
    private record Rank(int winner, String returnRow, Decision decision) {}

    private static String suffix(Node<Integer,Integer> node) {
        if (node.isSet(Node.RING_DUPLICATE)) return "r";
        if (node.isSet(Node.BOND_DUPLICATE)) return "b";
        return "";
    }

    private static List<Edge<Integer,Integer>> children(Branch branch, Rule1a<Integer,Integer> rule) {
        var edges = branch.tip.getOutEdges();
        rule.sort(branch.tip, edges);
        return edges;
    }

    private static int[] numbers(List<Edge<Integer,Integer>> edges) {
        return edges.stream().mapToInt(e -> e.getEnd().getAtomicNumNumerator()).toArray();
    }

    /** Breadth-first Rule 1a witness. Siblings use the stock recursive ordering. */
    private Decision decision(Node<Integer,Integer> root, int mark, int alternate) {
        var rule = new Rule1a<Integer,Integer>(this);
        var marked = new Branch(child(root, mark), root.getAtom() + "-" + mark);
        var unmarked = new Branch(child(root, alternate), root.getAtom() + "-" + alternate);
        var queue = new ArrayDeque<BranchPair>();
        queue.add(new BranchPair(marked, unmarked));
        while (!queue.isEmpty()) {
            var pair = queue.remove();
            var left = children(pair.marked, rule);
            var right = children(pair.unmarked, rule);
            var a = numbers(left);
            var b = numbers(right);
            int outcome = Arrays.compare(a, b);
            if (outcome != 0) {
                int sphere = pair.marked.path.split("-").length;
                return new Decision(sphere, pair.marked.path + "=" + Arrays.toString(a) + " / "
                        + pair.unmarked.path + "=" + Arrays.toString(b), outcome > 0);
            }
            for (int i = 0; i < left.size(); i++)
                queue.add(new BranchPair(pair.marked.descend(left.get(i)), pair.unmarked.descend(right.get(i))));
        }
        throw new AssertionError("No Rule 1a witness " + name);
    }

    private Rank rank(Node<Integer,Integer> root, int other, int mark, int ref) {
        var ports = new ArrayList<Edge<Integer,Integer>>();
        for (var edge : root.getOutEdges())
            if (edge.getEnd().getAtom() != other) ports.add(edge);
        if (ports.size() != 2 || ports.stream().noneMatch(e -> e.getEnd().getAtom() == ref))
            throw new AssertionError("invalid reference at " + root.getAtom());
        int alternate = ports.stream().map(e -> e.getEnd().getAtom()).filter(i -> i != mark).findFirst().orElseThrow();
        var comparison = new Rule1a<Integer,Integer>(this);
        var priority = comparison.sort(root, ports);
        if (!priority.isUnique()) throw new AssertionError("non-strict ranking " + name);
        var ret = child(child(root, mark), other);
        String row = ret.getOutEdges().stream().map(Edge::getEnd)
                .map(n -> n.getAtom() + suffix(n))
                .sorted().collect(Collectors.joining(","));
        var witness = decision(root, mark, alternate);
        int winner = ports.get(0).getEnd().getAtom();
        if (witness.markedWins != (winner == mark))
            throw new AssertionError("Rule 1a witness disagrees with stock sort: " + name);
        return new Rank(winner,
                ret.isSet(Node.RING_DUPLICATE) ? "ring-duplicate[" + row + "]" : "real[" + row + "]", witness);
    }

    private static String letter(boolean same, int a, int b, Rank first, Rank second) {
        return (same ^ (a != first.winner) ^ (b != second.winner)) ? "Z" : "E";
    }

    private void trace(String[] fields) {
        for (String atom : fields[1].split(",")) {
            int[] parts = tuple(atom);
            elements.add(parts[0]);
            masses.add(parts[1]);
        }
        for (String bond : fields[2].split(",")) edges.add(tuple(bond));
        int[] frame = tuple(fields[3]);
        int x = frame[0], y = frame[1], a = frame[2], b = frame[3];
        if (getBeg(0) != x || getEnd(0) != y || getBondOrder(0) != 2)
            throw new AssertionError("axis must be bond zero in frame order");
        int mark = masses.indexOf(13);
        if (mark < 0 || masses.lastIndexOf(13) != mark) throw new AssertionError("expected one 13C");
        boolean same = frame[4] == 1;
        var graph = new Digraph<Integer,Integer>(this, x);
        var first = graph.getRoot();
        var next = child(first, y);
        Rank firstFresh = rank(first, y, mark, a);
        graph.changeRoot(next);
        Rank secondInherited = rank(next, x, mark, b);
        Rank secondFresh = rank(new Digraph<Integer,Integer>(this, y).getRoot(), x, mark, b);

        var unit = new Sp2Bond<>(0, new Integer[]{x, y}, new Integer[]{a, b},
                same ? Sp2Bond.TOGETHER : Sp2Bond.OPPOSITE);
        new Labeller<Integer,Integer>().label(this, List.of(unit));
        Object assigned = getBondProp(0, CIP_LABEL_KEY);
        String stock = String.valueOf(assigned);
        if (!stock.equals(letter(same, a, b, firstFresh, secondInherited)))
            throw new AssertionError("rank reconstruction disagrees with stock Sp2Bond: " + name);
        System.out.println(String.join("\t", name, fields[3], "" + mark,
                Integer.toString(firstFresh.winner), "1a", firstFresh.returnRow,
                "" + secondFresh.winner, "1a", secondFresh.returnRow,
                "" + secondInherited.winner, "1a", secondInherited.returnRow,
                letter(same, a, b, firstFresh, secondFresh), stock,
                "" + firstFresh.decision.sphere, firstFresh.decision.rows,
                "" + secondFresh.decision.sphere, secondFresh.decision.rows,
                "" + secondInherited.decision.sphere, secondInherited.decision.rows));
    }

    public static void main(String[] args) throws Exception {
        System.out.println("skeleton\tframe\tmark\tfirst_fresh\tfirst_rule\tfirst_return"
                + "\tsecond_fresh\tsecond_rule\tsecond_return\tsecond_inherited\tinherited_rule"
                + "\tinherited_return\tfresh_letter\tstock_letter\tfirst_sphere\tfirst_rows"
                + "\tsecond_sphere\tsecond_rows\tinherited_sphere\tinherited_rows");
        try (var input = new BufferedReader(new InputStreamReader(System.in))) {
            for (String line; (line = input.readLine()) != null;) {
                String[] fields = line.split("\t", -1);
                new AsymmetricReturnTrace(fields[0]).trace(fields);
            }
        }
    }
}
