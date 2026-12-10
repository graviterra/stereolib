import java.io.BufferedReader;
import java.io.InputStreamReader;

/** Verify separately supplied physical ray pairs with stock Centres at two rule stages.
 * Input TSV rows: label, explicit atom numbers, indexed bonds, and semicolon-separated
 * root:rayA:rayB:expected1aSign:expectedThrough1bSign. Signs compare A with B.
 */
public final class PolycycleStageOracle {
    public static void main(String[] args) throws Exception {
        int cases = 0, pairs = 0, at1b = 0;
        try (var in = new BufferedReader(new InputStreamReader(System.in))) {
            String line;
            while ((line = in.readLine()) != null) {
                String[] cols = line.split("\\t", -1);
                if (cols.length != 4) throw new IllegalArgumentException("bad TSV row");
                var graph = new PolycycleAlkenePriorities.Mol();
                for (String z : cols[1].split(",")) graph.atom(Integer.parseInt(z));
                for (String bond : cols[2].split(",")) {
                    int[] b = java.util.Arrays.stream(bond.split(":")).mapToInt(Integer::parseInt).toArray();
                    graph.link(b[0], b[1], b[2]);
                }
                for (String query : cols[3].split(";")) {
                    int[] x = java.util.Arrays.stream(query.split(":")).mapToInt(Integer::parseInt).toArray();
                    if (x.length != 5) throw new IllegalArgumentException("bad comparison");
                    for (int stage = 0; stage < 2; stage++) {
                        int actual = PolycycleAlkenePriorities.oracle(graph, x[0], x[1], x[2], stage == 1);
                        if (actual != x[3 + stage]) throw new AssertionError(cols[0] + " " + query + " stage " + stage + " got " + actual);
                    }
                    pairs++;
                    if (x[3] == 0 && x[4] != 0) at1b++;
                }
                cases++;
            }
        }
        if (cases==0) throw new IllegalArgumentException("empty oracle input");
        System.out.printf("Stock Centres 1.0 agreed on %d physical comparisons at both stages across %d rows (%d first at Rule 1b).%n", pairs, cases, at1b);
    }
}
