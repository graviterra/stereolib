import com.simolecule.centres.Descriptor;
import com.simolecule.centres.Digraph;
import com.simolecule.centres.Edge;
import com.simolecule.centres.Node;
import com.simolecule.centres.config.Tetrahedral;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rule1b;
import com.simolecule.centres.rules.Rule2;
import com.simolecule.centres.rules.Rules;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/** Replay the exported atom records and oriented frames with the stock Centres 1.0 rules. */
public final class CentresIsotopeCalibration {
  private static int[] numbers(String text, String separator) {
    return Arrays.stream(text.split(separator)).mapToInt(Integer::parseInt).toArray();
  }

  private static Edge<Integer,Integer> arm(Node<Integer,Integer> node, int atom) {
    return node.getEdges().stream().filter(e -> e.isBeg(node) && e.getEnd().getAtom() == atom)
        .findFirst().orElseThrow();
  }

  @SuppressWarnings("unchecked")
  private static void site(CentresProbe graph, String frame, int entry, int steps) {
    var tree = new Digraph<>(graph,0);
    tree.expandAll();
    var node = arm(tree.getRoot(),entry).getEnd();
    for (int i = 1; i <= steps; ++i) node = arm(node,entry+i).getEnd();
    tree.changeRoot(node);
    int focus = entry+steps;
    String[] fields = frame.split(":");
    if (Integer.parseInt(fields[0]) != focus) throw new AssertionError(frame);
    Integer[] carriers = Arrays.stream(numbers(fields[2],",")).boxed().toArray(Integer[]::new);
    int cfg = switch (fields[1]) {
      case "S" -> Tetrahedral.LEFT;
      case "R" -> Tetrahedral.RIGHT;
      default -> throw new AssertionError(frame);
    };
    var center = new Tetrahedral<Integer,Integer>(focus,carriers,cfg);
    var one = new Rules<Integer,Integer>(new Rule1a<>(graph));
    var full = new Rules<Integer,Integer>(new Rule1a<>(graph),new Rule1b<>(graph),new Rule2<>(graph));
    var ring = arm(node,focus+1);
    var side = arm(node,focus+2);
    var copy = arm(ring.getEnd(),entry);
    var real = arm(side.getEnd(),focus+3);
    int atomic = one.compare(ring,side);
    int mixed = new Rule1b<>(graph).compare(copy,real);
    Descriptor hand = center.label(node,tree,full);
    if (!copy.getEnd().isSet(Node.RING_DUPLICATE) || real.getEnd().isDuplicate() ||
        atomic != 0 || mixed <= 0 || hand != Descriptor.R)
      throw new AssertionError(graph.name + " " + focus + " " + hand);
    if (steps == 2) {
      var fresh = new Digraph<>(graph,focus);
      var root = fresh.getRoot();
      Descriptor primary = center.label(root,fresh,full);
      int ringOrder = Integer.signum(full.compare(arm(root,focus+1),arm(root,focus-1)));
      boolean labelled = graph.getMassNum(focus+1) == 13;
      if (primary != (labelled ? Descriptor.S : Descriptor.Unknown) || ringOrder != (labelled ? 1 : 0))
        throw new AssertionError(graph.name + " fresh: " + primary + " " + ringOrder);
      System.out.printf("%s fresh C-%d C-16 vs C-14=%+d hand=%s%n",graph.name,focus,ringOrder,primary);
    }
    System.out.printf("%s retained C-%d Rule1a=%d mixed=%+d hand=%s%n",graph.name,focus,atomic,mixed,hand);
  }

  public static void main(String[] args) throws Exception {
    List<String> names = new ArrayList<>();
    for (String line : Files.readAllLines(Path.of(args[0]))) {
      if (!line.startsWith("graph\t")) continue;
      String[] fields = line.split("\t");
      int[][] atoms = Arrays.stream(fields[2].split(",")).map(s -> numbers(s,":")).toArray(int[][]::new);
      var graph = new CentresProbe(fields[1]) {
        @Override public int getCharge(Integer atom) { return atoms[atom][1]; }
        @Override public int getMassNum(Integer atom) { return atoms[atom][2]; }
      };
      for (int[] a : atoms) graph.elements.add(a[0]);
      for (String e : fields[3].split(",")) graph.edges.add(numbers(e,":"));
      if (atoms.length != 26 || atoms[16][2] != (graph.name.equals("carbon13") ? 13 : 0))
        throw new AssertionError("unexpected isotope export");
      site(graph,fields[4],3,1);
      site(graph,fields[5],13,2);
      names.add(graph.name);
    }
    if (!names.equals(List.of("baseline","carbon13"))) throw new AssertionError("missing graph");
  }
}
