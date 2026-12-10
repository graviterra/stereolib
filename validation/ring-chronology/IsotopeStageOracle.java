import com.simolecule.centres.Digraph;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rule1b;
import com.simolecule.centres.rules.Rule2;
import com.simolecule.centres.rules.Rules;
import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.util.Arrays;

/** Compare exported physical rays at a fresh root before and after isotope priority. */
public final class IsotopeStageOracle {
    static int[] numbers(String field) {
        return Arrays.stream(field.split(":")).mapToInt(Integer::parseInt).toArray();
    }

    @SuppressWarnings("unchecked")
    static int sign(CentresProbe graph, int[] query, boolean useMass) {
        var root = new Digraph<Integer,Integer>(graph).init(query[0]);
        var rules = new Rules<>(new Rule1a<>(graph), new Rule1b<>(graph));
        if (useMass) rules.add(new Rule2<>(graph));
        return Integer.signum(rules.compare(SharedIsotopePriorities.arm(root, query[1]),
                                            SharedIsotopePriorities.arm(root, query[2])));
    }

    public static void main(String[] args) throws Exception {
        int cases = 0, pairs = 0, isotopeDecisions = 0;
        try (var in = new BufferedReader(new InputStreamReader(System.in))) {
            String line;
            while ((line = in.readLine()) != null) {
                String[] fields = line.split("\t", -1);
                if (fields.length != 4) throw new IllegalArgumentException("Expected four TSV fields");
                int[][] atoms = Arrays.stream(fields[1].split(","))
                        .map(IsotopeStageOracle::numbers).toArray(int[][]::new);
                var graph = new CentresProbe(fields[0]) {
                    @Override public int getMassNum(Integer atom) { return atoms[atom][1]; }
                    @Override public int getBondOrder(Integer bond) { return edges.get(bond)[2]; }
                };
                for (int[] atom : atoms) graph.elements.add(atom[0]);
                for (String edge : fields[2].split(",")) graph.edges.add(numbers(edge));
                for (String entry : fields[3].split(";")) {
                    int[] query = numbers(entry);
                    if (query.length != 5) throw new IllegalArgumentException("Expected five query fields");
                    int before = sign(graph, query, false), after = sign(graph, query, true);
                    if (query[3] != before || query[4] != after)
                        throw new AssertionError(fields[0] + " " + entry + " got " + before + "," + after);
                    if (before == 0 && after != 0) isotopeDecisions++;
                    pairs++;
                }
                cases++;
            }
        }
        if (pairs == 0) throw new IllegalArgumentException("Empty comparison panel");
        System.out.printf("Stock Centres 1.0: %d physical pairs across %d inputs agreed at both stages; %d decided by Rule 2.%n",
                          pairs, cases, isotopeDecisions);
    }
}
