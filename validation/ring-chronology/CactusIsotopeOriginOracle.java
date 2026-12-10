import com.simolecule.centres.Digraph;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rule1b;
import com.simolecule.centres.rules.Rule2;
import com.simolecule.centres.rules.Rules;
import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.util.Arrays;

/** Read the same fresh-root isotope comparison with and without the stock ring-origin rule. */
public final class CactusIsotopeOriginOracle {
    @SuppressWarnings("unchecked")
    private static int compare(CentresProbe graph, int[] query, boolean includeOrigins) {
        var root = new Digraph<>(graph, query[0]).getRoot();
        var rules = new Rules<>(new Rule1a<>(graph));
        if (includeOrigins) rules.add(new Rule1b<>(graph));
        rules.add(new Rule2<>(graph));
        return Integer.signum(rules.compare(SharedIsotopePriorities.arm(root, query[1]),
                                            SharedIsotopePriorities.arm(root, query[2])));
    }

    public static void main(String[] args) throws Exception {
        int sources = 0, pairs = 0, reversals = 0;
        try (var input = new BufferedReader(new InputStreamReader(System.in))) {
            String line;
            while ((line = input.readLine()) != null) {
                String[] fields = line.split("\t", -1);
                if (fields.length != 4) throw new IllegalArgumentException("Expected four TSV fields");
                int[][] atoms = Arrays.stream(fields[1].split(","))
                        .map(IsotopeStageOracle::numbers).toArray(int[][]::new);
                var graph = new CentresProbe(fields[0]) {
                    @Override public int getMassNum(Integer atom) { return atoms[atom][1]; }
                    @Override public int getBondOrder(Integer bond) { return edges.get(bond)[2]; }
                };
                for (int[] element : atoms) graph.elements.add(element[0]);
                for (String bond : fields[2].split(",")) graph.edges.add(IsotopeStageOracle.numbers(bond));
                for (String entry : fields[3].split(";")) {
                    int[] q = IsotopeStageOracle.numbers(entry);
                    if (q.length != 5) throw new IllegalArgumentException("Expected five query fields");
                    int masked = compare(graph, q, false), full = compare(graph, q, true);
                    if (masked != q[3] || full != q[4])
                        throw new AssertionError(fields[0] + " " + entry + " got " + masked + "," + full);
                    if (masked * full < 0) reversals++;
                    pairs++;
                }
                sources++;
            }
        }
        if (pairs == 0) throw new IllegalArgumentException("Empty comparison panel");
        System.out.printf("Stock Centres: %d of %d signed comparisons reversed on removing Rule 1b (%d inputs).%n",
                          reversals, pairs, sources);
    }
}
