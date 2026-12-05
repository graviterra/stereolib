import com.simolecule.centres.Descriptor;
import com.simolecule.centres.Digraph;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.rules.*;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.HashSet;

/** Locate the first assigning rule for the cage alkene, in both directions. */
public final class CentresAlkeneValence {
  private static int[] row(String s) {
    return Arrays.stream(s.split(":")).mapToInt(Integer::parseInt).toArray();
  }

  @SuppressWarnings("unchecked")
  private static Descriptor[] labels(CentresProbe m, int[] f, boolean reversed) {
    int i = reversed ? 1 : 0;
    Integer[] ends = {f[i], f[1-i]};
    Integer[] carriers = {f[2+i], f[3-i]};
    int axis = -1;
    for (int b : m.getBonds(ends[0]))
      if (m.getOther(b,ends[0]).equals(ends[1]) && m.getBondOrder(b) == 2) axis = b;
    if (axis < 0) throw new AssertionError("missing axis");
    var unit = new Sp2Bond<>(axis,ends,carriers,f[4] == 1 ? Sp2Bond.TOGETHER : Sp2Bond.OPPOSITE);
    Descriptor[] result = new Descriptor[3];
    var one = new Rule1a<>(m);
    var dup = new Rule1b<>(m);
    var mass = new Rule2<>(m);
    var stages = java.util.List.of(new Rules<>(one),new Rules<>(one,dup),new Rules<>(one,dup,mass));
    for (int n = 0; n < stages.size(); n++) {
      unit.setDigraph(new Digraph<>(m));
      result[n] = unit.label(stages.get(n));
    }
    return result;
  }

  public static void main(String[] args) throws Exception {
    var seen = new HashSet<String>();
    for (String line : Files.readAllLines(Path.of(args[0]))) {
      if (!line.startsWith("graph\tcage-")) continue;
      String[] fields = line.split("\t");
      int[][] atoms = Arrays.stream(fields[2].split(",")).map(CentresAlkeneValence::row).toArray(int[][]::new);
      var graph = new CentresProbe(fields[1]) {
        @Override public int getMassNum(Integer a) { return atoms[a][1]; }
        @Override public int getBondOrder(Integer b) { return edges.get(b)[2]; }
      };
      for (int[] a : atoms) graph.elements.add(a[0]);
      for (String b : fields[3].split(",")) graph.edges.add(row(b));
      int[] f = row(fields[4]);
      boolean fluorine = atoms[26][0] == 9 || atoms[27][0] == 9;
      boolean top = atoms[26][0] == 9 || atoms[26][1] == 2;
      boolean bottom = atoms[27][0] == 9 || atoms[27][1] == 2;
      var z = top ? Descriptor.Z : bottom ? Descriptor.E : Descriptor.Unknown;
      Descriptor[] expected = {Descriptor.Unknown, fluorine ? z : Descriptor.Unknown, z};
      if (!Arrays.equals(labels(graph,f,false),expected) || !Arrays.equals(labels(graph,f,true),expected))
        throw new AssertionError(graph.name + " stage or direction mismatch");
      if (!seen.add(graph.name)) throw new AssertionError("duplicate fixture");
      System.out.printf("%s both directions through 1a/1b/2 = %s%n",graph.name,Arrays.toString(expected));
    }
    if (seen.size() != 10) throw new AssertionError("expected ten cage controls");
  }
}
