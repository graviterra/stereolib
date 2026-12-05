import java.nio.file.Path;
import com.simolecule.centres.*;
import com.simolecule.centres.config.Tetrahedral;
import com.simolecule.centres.rules.*;

/** Query one occurrence on an explicitly constructed digraph. The auxiliary
 * label call is forced even when the stock scheduler can skip it at the root. */
public final class CentresFixedAuxiliary {
  private static Tetrahedral<Integer,Integer> config(int[] frame) {
    return new Tetrahedral<>(frame[0], CentresOxaziridineRoot.carriers(frame), frame[1]);
  }

  private static Node<Integer,Integer> real(Digraph<Integer,Integer> graph, int atom) {
    var nodes = graph.getNodes(atom).stream().filter(n -> !n.isDuplicate()).toList();
    if (nodes.size() != 1) throw new IllegalArgumentException("expected one real visit at " + atom);
    return nodes.get(0);
  }

  private static String label(CentresProbe mol, int root, boolean active, boolean measuredRoot) {
    var graph = new Digraph<Integer,Integer>(mol);
    graph.init(root);
    var tree = new CentresAuxiliaryDistance.Tree(graph);
    var target = real(graph, 0);
    for (int[] frame : mol.frames) {
      if (frame[0] == 0 || (frame[0] == root && !measuredRoot)) continue;
      var node = real(graph, frame[0]);
      var hand = config(frame).label(node, graph, new Rule1a<>(mol));
      if (hand != Descriptor.R && hand != Descriptor.S) throw new AssertionError("Rule 1a donor");
      node.setAux(hand);
    }
    // The construction case uses the release's actual comparator. The
    // intervention changes only a comparison between two ring duplicates.
    Rule1b<Integer,Integer> metric = active
        ? new CentresAuxiliaryDistance.Metric(mol, tree, target, true,
            new CentresAuxiliaryDistance.Measurements(false))
        : new Rule1b<>(mol);
    var stages = java.util.List.<SequenceRule<Integer,Integer>>of(new Rule1a<>(mol), metric,
        new Rule2<>(mol), new Rule3<>(mol), new Rule4a<>(mol), new Rule4b<>(mol),
        new Rule4c<>(mol), new Rule5New<>(mol), new Rule6<>(mol));
    @SuppressWarnings("unchecked") // The release exposes only a generic varargs constructor.
    var rules = new Rules<Integer,Integer>();
    stages.forEach(rules::add);
    var result = config(mol.frames.get(0)).label(target, graph, rules);
    var left = target.getEdges(mol.frames.get(1)[0]).get(0);
    var right = target.getEdges(mol.frames.get(2)[0]).get(0);
    int first = 0;
    while (first < stages.size() && stages.get(first).recursiveCompare(left, right) == 0) ++first;
    int expected = !active ? 1 : !measuredRoot ? 4 : result == Descriptor.Unknown ? 9 : 7;
    if (first != expected) throw new AssertionError("first differing rule index " + first + ", expected " + expected);
    return result.toString();
  }

  public static void main(String[] args) throws Exception {
    for (String arg : args) {
      var file = Path.of(arg);
      var mol = CentresPublishedMetric.read(file);
      for (var arm : mol.frames.subList(1,3)) {
        for (boolean active : new boolean[]{false,true}) {
          for (boolean measured : new boolean[]{false,true}) {
            System.out.printf("%s %d %s %s %s%n", file.getFileName(), arm[0],
                active ? "auxiliary" : "construction", measured ? "measured" : "withheld",
                label(mol, arm[0], active, measured));
          }
        }
      }
    }
  }
}
