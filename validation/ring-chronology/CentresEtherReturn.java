import com.simolecule.centres.Digraph;
import com.simolecule.centres.Edge;
import com.simolecule.centres.Node;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rule1b;
import com.simolecule.centres.rules.Rules;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

/** Read the explicit charged graphs exported by OutwardEtherReturn. */
public final class CentresEtherReturn {
  private static Edge<Integer,Integer> arm(Node<Integer,Integer> n, int atom) {
    return n.getEdges().stream().filter(e -> e.isBeg(n) && e.getEnd().getAtom() == atom)
        .findFirst().orElseThrow();
  }

  private static int[] pair(String text) {
    String[] fields = text.split(":");
    return new int[]{Integer.parseInt(fields[0]), Integer.parseInt(fields[1])};
  }

  @SuppressWarnings("unchecked")
  private static int replay(String line) {
    String[] fields = line.split("\t");
    int f = Integer.parseInt(fields[1]);
    List<Integer> charges = new ArrayList<>();
    CentresProbe m = new CentresProbe("cyclic ether") {
      @Override public int getCharge(Integer atom) { return charges.get(atom); }
    };
    for (String atom : fields[2].split(",")) {
      int[] spec = pair(atom);
      m.elements.add(spec[0]);
      charges.add(spec[1]);
    }
    for (String edge : fields[3].split(",")) m.edges.add(pair(edge));
    var one = new Rules<Integer,Integer>(new Rule1a<>(m));
    var two = new Rules<Integer,Integer>(new Rule1a<>(m), new Rule1b<>(m));
    var retained = new Digraph<>(m, 0);
    retained.expandAll();
    var current = retained.getRoot();
    for (int a = 1; a <= f; a++) current = arm(current,a).getEnd();
    retained.changeRoot(current);
    var ring = arm(current,f+1);
    var side = arm(current,f+2);
    if (!arm(ring.getEnd(),0).getEnd().isSet(Node.RING_DUPLICATE) ||
        arm(side.getEnd(),f+3).getEnd().isSet(Node.RING_DUPLICATE) ||
        one.compare(ring,side) != 0 || two.compare(ring,side) <= 0)
      throw new AssertionError("retained oxygen comparison at " + f);
    var fresh = new Digraph<>(m,f).getRoot();
    int rebuilt = Integer.signum(one.compare(arm(fresh,f+1),arm(fresh,f+2)));
    System.out.printf("size=%d retained Rule1a=0 through Rule1b=+1 rebuilt Rule1a=%+d%n",f+2,rebuilt);
    return f;
  }

  public static void main(String[] args) throws Exception {
    var found = new ArrayList<Integer>();
    for (String line : Files.readAllLines(Path.of(args[0])))
      if (line.startsWith("ether\t")) found.add(replay(line));
    if (!found.equals(List.of(1,2,3,6))) throw new AssertionError("missing ether graph");
  }
}
