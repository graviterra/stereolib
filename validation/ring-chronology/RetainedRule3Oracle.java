import com.simolecule.centres.BaseMol;
import com.simolecule.centres.Labeller;
import com.simolecule.centres.config.Configuration;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.config.Tetrahedral;
import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/** Run the stock full labeller from physical geometries supplied before CIP assignment. */
public final class RetainedRule3Oracle {
    static int[] numbers(String field) {
        return Arrays.stream(field.split(":")).mapToInt(Integer::parseInt).toArray();
    }
    static int edge(CentresProbe mol, int a, int b) {
        for (int e : mol.getBonds(a)) if (mol.getOther(e, a) == b) return e;
        throw new IllegalArgumentException("Missing geometry edge");
    }
    public static void main(String[] args) throws Exception {
        int records = 0, bonds = 0, centers = 0;
        try (var in = new BufferedReader(new InputStreamReader(System.in))) {
            String line;
            while ((line = in.readLine()) != null) {
                String[] cols = line.split("\t", -1);
                if (cols.length != 6) throw new IllegalArgumentException("Expected six fields");
                int[][] atoms = Arrays.stream(cols[1].split(",")).map(RetainedRule3Oracle::numbers).toArray(int[][]::new);
                Map<Integer,Object> labels = new HashMap<>();
                var mol = new CentresProbe(cols[0]) {
                    @Override public int getMassNum(Integer a) { return atoms[a][1]; }
                    @Override public int getBondOrder(Integer b) { return edges.get(b)[2]; }
                    @Override public void setBondProp(Integer b, String key, Object value) {
                        if (key.equals(BaseMol.CIP_LABEL_KEY)) labels.put(b, value);
                    }
                };
                for (int[] a : atoms) mol.elements.add(a[0]);
                for (String b : cols[2].split(",")) mol.edges.add(numbers(b));
                List<Configuration<Integer,Integer>> configs = new ArrayList<>();
                List<Integer> axes = new ArrayList<>();
                for (String frame : cols[3].split(";")) {
                    int[] f = numbers(frame);
                    int axis = edge(mol, f[0], f[1]);
                    if (mol.getBondOrder(axis) != 2 || f.length != 5) throw new IllegalArgumentException(frame);
                    configs.add(new Sp2Bond<>(axis,new Integer[]{f[0],f[1]},new Integer[]{f[2],f[3]},
                            f[4] == 1 ? Sp2Bond.TOGETHER : Sp2Bond.OPPOSITE));
                    axes.add(axis);
                }
                String[] tetra = cols[5].split(":");
                if (!cols[5].isEmpty()) {
                    Integer[] neighbors = Arrays.stream(tetra,1,5).map(Integer::valueOf).toArray(Integer[]::new);
                    configs.add(new Tetrahedral<>(Integer.valueOf(tetra[0]), neighbors,
                            tetra[5].equals("1") ? Tetrahedral.RIGHT : Tetrahedral.LEFT));
                }
                new Labeller<Integer,Integer>().label(mol,configs);
                String[] expected = cols[4].split(",");
                if (expected.length != axes.size()) throw new IllegalArgumentException("Wrong label count");
                for (int i=0; i<axes.size(); i++) {
                    Object actual = labels.get(axes.get(i));
                    if (!expected[i].equals(String.valueOf(actual))) throw new AssertionError(cols[0]+" bond "+axes.get(i)+" expected "+expected[i]+" got "+actual);
                    bonds++;
                }
                if (!cols[5].isEmpty()) {
                    Object actual = mol.getAtomProp(Integer.valueOf(tetra[0]), BaseMol.CIP_LABEL_KEY);
                    if (!tetra[6].equals(String.valueOf(actual))) throw new AssertionError(cols[0]+" tetra expected "+tetra[6]+" got "+actual);
                    centers++;
                }
                records++;
            }
        }
        if (records == 0) throw new IllegalArgumentException("Empty panel");
        System.out.printf("Stock Centres 1.0 assigned %d double bonds and %d tetrahedral foci across %d supplied records.%n", bonds, centers, records);
    }
}
