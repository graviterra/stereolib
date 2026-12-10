import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.util.Arrays;

/** Report the two fresh-root signs of an ordered, all-explicit connection table. */
public final class FreshIsotopeOrder {
    public static void main(String[] args) throws Exception {
        try (var input = new BufferedReader(new InputStreamReader(System.in))) {
            String row;
            while ((row = input.readLine()) != null) {
                String[] fields = row.split("\t", -1);
                if (fields.length != 3) throw new IllegalArgumentException("Expected atoms, bonds and query");
                int[][] atoms = Arrays.stream(fields[0].split(","))
                        .map(IsotopeStageOracle::numbers).toArray(int[][]::new);
                var graph = new CentresProbe("fresh isotope order") {
                    @Override public int getMassNum(Integer atom) { return atoms[atom][1]; }
                    @Override public int getBondOrder(Integer bond) { return edges.get(bond)[2]; }
                };
                for (int[] atom : atoms) graph.elements.add(atom[0]);
                for (String bond : fields[1].split(",")) graph.edges.add(IsotopeStageOracle.numbers(bond));
                int[] query = IsotopeStageOracle.numbers(fields[2]);
                if (query.length != 3) throw new IllegalArgumentException("Expected a root and two carriers");
                int before = IsotopeStageOracle.sign(graph, query, false);
                int after = IsotopeStageOracle.sign(graph, query, true);
                System.out.println(before + "\t" + after);
            }
        }
    }
}
