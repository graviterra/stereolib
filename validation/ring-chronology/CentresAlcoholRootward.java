import com.simolecule.centres.Digraph;
import com.simolecule.centres.Edge;
import com.simolecule.centres.Node;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rule1b;
import com.simolecule.centres.rules.Rule2;
import com.simolecule.centres.rules.Rules;
import java.util.List;

/** Check the C-11 H/D control with the unmodified Centres 1.0 ranking rules. */
public final class CentresAlcoholRootward {
  private static CentresProbe alcohol() {
    CentresProbe m = new CentresProbe("C-11 isotopic alcohol") {
      @Override public int getMassNum(Integer atom) {
        return atom == 41 ? 1 : atom == 42 ? 2 : 0;
      }
    };
    for (int i = 0; i < 68; i++) m.elements.add(i == 0 ? 8 : i <= 25 ? 6 : 1);
    for (int[] bond : new int[][] {
        {0,1},{1,2},{1,10},{2,3},{3,4},{4,5},{2,8},{8,9},{9,5},{2,7},{7,6},{6,5},
        {10,11},{11,12},{12,13},{13,14},{14,15},{15,13},{10,16},{16,17},{17,18},
        {18,19},{19,20},{20,18},{10,21},{21,22},{22,23},{23,24},{24,25},{25,23}
    }) m.edges.add(bond);
    int[] parents = {1,0,3,3,4,4,5,6,6,7,7,8,8,9,9,11,11,12,12,13,14,14,15,15,
        16,16,17,17,18,19,19,20,20,21,21,22,22,23,24,24,25,25};
    for (int i = 0; i < parents.length; i++) m.edges.add(new int[]{parents[i], i+26});
    return m;
  }

  private static Edge<Integer,Integer> arm(Node<Integer,Integer> node, int atom) {
    return node.getEdges().stream().filter(e -> e.isBeg(node) && e.getEnd().getAtom() == atom)
        .findFirst().orElseThrow();
  }

  @SuppressWarnings("unchecked")
  public static void main(String[] args) {
    CentresProbe m = alcohol();
    var one = new Rules<Integer,Integer>(new Rule1a<>(m));
    var two = new Rules<Integer,Integer>(new Rule1a<>(m), new Rule1b<>(m));
    var mass = new Rules<Integer,Integer>(new Rule1a<>(m), new Rule1b<>(m), new Rule2<>(m));
    var retained = new Digraph<>(m, 11);
    retained.expandAll();
    var root = retained.getRoot();
    var order = List.of(10,12,42,41);
    for (int i = 1; i < order.size(); i++)
      if (mass.compare(arm(root, order.get(i-1)), arm(root, order.get(i))) <= 0)
        throw new AssertionError("C-11 order");
    var c1 = arm(arm(root,10).getEnd(),1).getEnd();
    retained.changeRoot(c1);
    var a = arm(c1,2);
    var b = arm(c1,10);
    if (one.compare(a,b) != 0 || two.compare(a,b) >= 0)
      throw new AssertionError("C-11 construction, C-1 carbon arms");
    var fresh = new Digraph<>(m,1).getRoot();
    if (one.compare(arm(fresh,2),arm(fresh,10)) != 0 || two.compare(arm(fresh,2),arm(fresh,10)) <= 0)
      throw new AssertionError("fresh C-1");
    System.out.println("C-11: C-10 > C-12 > D > H. At C-1: C-2 = C-10 under Rule 1a in both trees. Rule 1b favors C-10 in the C-11 tree and C-2 in the C-1 tree.");
  }
}
