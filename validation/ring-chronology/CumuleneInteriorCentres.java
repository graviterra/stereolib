// Read explicit atoms, bonds and coordinate-derived frames with the pinned Centres core.
import com.simolecule.centres.Labeller;
import com.simolecule.centres.config.Configuration;
import com.simolecule.centres.config.ExtendedCisTrans;
import com.simolecule.centres.config.ExtendedTetrahedral;
import com.simolecule.centres.config.Tetrahedral;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

class CumuleneInteriorCentres extends CentresProbe {
  private final List<Integer> charges = new ArrayList<>();
  private Object bondLabel;

  CumuleneInteriorCentres(String name) { super(name); }
  @Override public int getCharge(Integer atom) { return charges.get(atom); }
  @Override public int getBondOrder(Integer bond) { return edges.get(bond)[2]; }
  @Override public void setBondProp(Integer bond, String key, Object value) {
    if (CIP_LABEL_KEY.equals(key)) bondLabel = value;
  }

  private String label(Path input, int direction) throws Exception {
    Integer axialFocus = null;
    List<Configuration<Integer,Integer>> configurations = new ArrayList<>();
    for (String line : Files.readAllLines(input)) {
      String[] fields = line.split(" ");
      int[] v = Arrays.stream(fields).skip(1).mapToInt(Integer::parseInt).toArray();
      switch (fields[0]) {
        case "A" -> { elements.add(v[0]); charges.add(v[1]); }
        case "B" -> edges.add(v);
        case "T" -> configurations.add(new Tetrahedral<>(v[0],
            new Integer[]{v[1],v[2],v[3],v[4]}, v[5]));
        case "X" -> configurations.add(new ExtendedCisTrans<>(v[4],
            new Integer[]{v[direction],v[1-direction]}, new Integer[]{v[2+direction],v[3-direction]}, v[5]));
        case "Y" -> {
          // Midpoint, two ends, two ligands on each end, coordinate hand.
          axialFocus = v[0];
          int near = direction == 0 ? 3 : 5;
          int far = direction == 0 ? 5 : 3;
          configurations.add(new ExtendedTetrahedral<>(
              new Integer[]{axialFocus, v[1+direction], v[2-direction]},
              new Integer[]{v[near], v[near+1], v[far], v[far+1]}, v[7]));
        }
        default -> throw new IllegalArgumentException(line);
      }
    }
    new Labeller<Integer,Integer>().label(this, configurations);
    Object label = axialFocus == null ? bondLabel : getAtomProp(axialFocus, CIP_LABEL_KEY);
    return label == null ? "tie" : label.toString();
  }

  public static void main(String[] args) throws Exception {
    for (String filename : args) {
      for (int direction = 0; direction < 2; direction++) {
        var mol = new CumuleneInteriorCentres(filename);
        System.out.println(filename + " " + direction + " " + mol.label(Path.of(filename), direction));
      }
    }
  }
}
