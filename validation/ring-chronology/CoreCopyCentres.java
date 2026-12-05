// Input is the unmodified text export from CoreCopyControl.lean.
import com.simolecule.centres.Labeller;
import com.simolecule.centres.config.Configuration;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.config.Tetrahedral;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

class CoreCopyCentres extends CentresProbe {
  private final List<Integer> charges = new ArrayList<>();
  private final List<Configuration<Integer,Integer>> sites = new ArrayList<>();
  private Object label;

  CoreCopyCentres(String name) { super(name); }
  @Override public int getCharge(Integer atom) { return charges.get(atom); }
  @Override public int getBondOrder(Integer bond) { return edges.get(bond)[2]; }
  @Override public void setBondProp(Integer bond, String key, Object value) {
    if (CIP_LABEL_KEY.equals(key)) label = value;
  }

  private void add(String line, int direction) {
    String[] fields = line.split(" ");
    int[] v = Arrays.stream(fields).skip(1).mapToInt(Integer::parseInt).toArray();
    switch (fields[0]) {
      case "A" -> { elements.add(v[0]); charges.add(v[1]); }
      case "B" -> edges.add(v);
      case "T" -> sites.add(new Tetrahedral<>(v[0], new Integer[]{v[1],v[2],v[3],v[4]}, v[5]));
      case "D" -> {
        for (Integer bond : getBonds(v[0])) {
          if (getOther(bond, v[0]) == v[1] && getBondOrder(bond) == 2) {
            sites.add(new Sp2Bond<>(bond, new Integer[]{v[direction],v[1-direction]},
                new Integer[]{v[2+direction],v[3-direction]}, v[4]));
            new Labeller<Integer,Integer>().label(this, sites);
            System.out.println(name + " " + direction + " " + (label == null ? "none" : label));
            return;
          }
        }
        throw new IllegalArgumentException("Missing target double bond");
      }
      default -> throw new IllegalArgumentException(line);
    }
  }

  public static void main(String[] args) throws Exception {
    List<String> lines = Files.readAllLines(Path.of(args[0]));
    for (int direction = 0; direction < 2; direction++) {
      CoreCopyCentres mol = null;
      for (String line : lines) {
        if (line.startsWith("CASE ")) mol = new CoreCopyCentres(line.split(" ")[1]);
        else if (!line.isBlank() && mol != null) mol.add(line, direction);
      }
    }
  }
}
