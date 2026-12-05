import com.simolecule.centres.Descriptor;
import com.simolecule.centres.Digraph;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rule1b;
import com.simolecule.centres.rules.Rule2;
import com.simolecule.centres.rules.Rules;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.LinkedHashSet;
import java.util.Set;

/** Feed the same carriers and face to the stock primary alkene reader in both directions. */
public final class CentresAlkeneRefinement {
  private enum Through { RULE_1A, RULE_1B, RULE_2 }

  private static int[] values(String text) {
    return Arrays.stream(text.split(":")).mapToInt(Integer::parseInt).toArray();
  }

  @SuppressWarnings("unchecked")
  private static Descriptor label(CentresProbe graph, int[] f, boolean reverse, Through through) {
    int from = reverse ? 1 : 0;
    var foci = new Integer[]{f[from], f[1-from]};
    var carriers = new Integer[]{f[2+from], f[3-from]};
    int axis = -1;
    for (int edge : graph.getBonds(foci[0])) {
      if (graph.getOther(edge,foci[0]).equals(foci[1]) && graph.getBondOrder(edge) == 2)
        axis = edge;
    }
    if (axis < 0) throw new AssertionError("missing double bond");
    var bond = new Sp2Bond<Integer,Integer>(axis,foci,carriers,
        f[4] == 1 ? Sp2Bond.TOGETHER : Sp2Bond.OPPOSITE);
    bond.setDigraph(new Digraph<>(graph));
    if (through == Through.RULE_1A) return bond.label(new Rules<>(new Rule1a<>(graph)));
    if (through == Through.RULE_1B) return bond.label(new Rules<>(new Rule1a<>(graph),new Rule1b<>(graph)));
    return bond.label(new Rules<>(new Rule1a<>(graph),new Rule1b<>(graph),new Rule2<>(graph)));
  }

  public static void main(String[] args) throws Exception {
    Set<String> seen = new LinkedHashSet<>();
    for (String line : Files.readAllLines(Path.of(args[0]))) {
      if (!line.startsWith("graph\t")) continue;
      var fields = line.split("\t");
      var atoms = Arrays.stream(fields[2].split(",")).map(CentresAlkeneRefinement::values).toArray(int[][]::new);
      var graph = new CentresProbe(fields[1]) {
        @Override public int getMassNum(Integer atom) { return atoms[atom][1]; }
        @Override public int getBondOrder(Integer edge) { return edges.get(edge)[2]; }
      };
      for (var a : atoms) graph.elements.add(a[0]);
      for (var e : fields[3].split(",")) graph.edges.add(values(e));
      var frame = values(fields[4]);
      var forward = label(graph,frame,false,Through.RULE_2);
      var reverse = label(graph,frame,true,Through.RULE_2);
      var atomicForward = label(graph,frame,false,Through.RULE_1A);
      var atomicReverse = label(graph,frame,true,Through.RULE_1A);
      var beforeMassForward = label(graph,frame,false,Through.RULE_1B);
      var beforeMassReverse = label(graph,frame,true,Through.RULE_1B);
      boolean archive = graph.name.equals("saved-13-7") || graph.name.equals("saved-35-16");
      Descriptor expected;
      if (archive) {
        expected = Descriptor.E;
      } else {
        expected = switch (graph.name) {
          case "isotope-3-7", "isotope-5-8" -> Descriptor.Z;
          case "isotope-3-8", "isotope-5-7" -> Descriptor.E;
          case "isotope-0-0", "isotope-0-7", "isotope-0-8", "isotope-3-0", "isotope-5-0" -> Descriptor.Unknown;
          default -> throw new AssertionError(graph.name);
        };
      }
      if (forward != expected || reverse != (archive ? Descriptor.Z : expected) ||
          atomicForward != (archive ? Descriptor.E : Descriptor.Unknown) ||
          atomicReverse != (archive ? Descriptor.Z : Descriptor.Unknown) ||
          beforeMassForward != atomicForward || beforeMassReverse != atomicReverse)
        throw new AssertionError(graph.name + " inconsistent descriptors");
      System.out.printf("%s %d-first/%d-first through-1a=%s/%s through-1b=%s/%s through-2=%s/%s%n",
          graph.name,frame[0],frame[1],atomicForward,atomicReverse,beforeMassForward,beforeMassReverse,forward,reverse);
      if (!seen.add(graph.name)) throw new AssertionError("duplicate graph");
    }
    if (seen.size() != 11) throw new AssertionError("expected two archived rings and nine isotope fixtures");
  }
}
