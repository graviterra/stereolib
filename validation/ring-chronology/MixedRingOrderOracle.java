import com.simolecule.centres.Labeller;
import com.simolecule.centres.config.Configuration;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.config.Tetrahedral;
import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Read explicit alkene and tetrahedral frames, then check an atom (u) or bond (u:v).
 * The TSV uses e for Centres seqTrans, z for seqCis, and - for an absent label.
 * An optional eighth field checks additional atom:letter assignments on the same graph.
 */
public final class MixedRingOrderOracle extends CentresProbe {
    // Centres compares carrier objects by identity, including atom indices above 127.
    private final List<Integer> atoms = new ArrayList<>();
    private final List<Integer> bonds = new ArrayList<>();
    private final List<List<Integer>> incident = new ArrayList<>();
    private final List<Integer> masses = new ArrayList<>();
    private final Map<Integer, Map<String, Object>> bondProperties = new HashMap<>();

    private MixedRingOrderOracle(String name) { super(name); }
    @Override public Integer getAtom(int index) { return atoms.get(index); }
    @Override public Integer getBond(int index) { return bonds.get(index); }
    @Override public Integer getBeg(Integer bond) { return getAtom(edges.get(bond)[0]); }
    @Override public Integer getEnd(Integer bond) { return getAtom(edges.get(bond)[1]); }
    @Override public Iterable<Integer> getBonds(Integer atom) { return incident.get(atom); }
    @Override public int getMassNum(Integer atom) { return masses.get(atom); }
    @Override public int getBondOrder(Integer bond) { return edges.get(bond)[2]; }
    @Override public void setBondProp(Integer bond, String key, Object value) {
        bondProperties.computeIfAbsent(bond, ignored -> new HashMap<>()).put(key, value);
    }
    @Override @SuppressWarnings("unchecked")
    public <V> V getBondProp(Integer bond, String key) {
        return (V) bondProperties.getOrDefault(bond, Map.of()).get(key);
    }

    private static int[] tuple(String field, int width) {
        String[] parts = field.split(":", -1);
        if (parts.length != width) throw new IllegalArgumentException("Invalid tuple " + field);
        return Arrays.stream(parts).mapToInt(Integer::parseInt).toArray();
    }

    private static boolean bit(int value) {
        if (value != 0 && value != 1) throw new IllegalArgumentException("Invalid geometry bit " + value);
        return value == 1;
    }

    private int bondBetween(int first, int second) {
        for (int bond : getBonds(first)) if (getOther(bond, first) == second) return bond;
        throw new IllegalArgumentException(name + ": missing bond " + first + "-" + second);
    }

    private void check(String[] fields) {
        for (String field : fields[1].split(",")) {
            int[] atom = tuple(field, 2);
            atoms.add(atoms.size());
            incident.add(new ArrayList<>());
            elements.add(atom[0]);
            masses.add(atom[1]);
        }
        for (String field : fields[2].split(",")) {
            int[] edge = tuple(field, 3);
            Integer bond = bonds.size();
            bonds.add(bond);
            edges.add(edge);
            incident.get(edge[0]).add(bond);
            incident.get(edge[1]).add(bond);
        }
        List<Configuration<Integer,Integer>> configurations = new ArrayList<>();
        Set<Integer> axes = new HashSet<>();
        if (!fields[3].isEmpty()) for (String field : fields[3].split(";")) {
            int[] geometry = tuple(field, 5);
            int axis = bondBetween(geometry[0], geometry[1]);
            if (!axes.add(axis) || getBondOrder(axis) != 2 || geometry[2] == geometry[1] || geometry[3] == geometry[0])
                throw new IllegalArgumentException(name + ": invalid alkene frame " + field);
            bondBetween(geometry[0], geometry[2]);
            bondBetween(geometry[1], geometry[3]);
            configurations.add(new Sp2Bond<>(getBond(axis), new Integer[]{getAtom(geometry[0]), getAtom(geometry[1])},
                    new Integer[]{getAtom(geometry[2]), getAtom(geometry[3])}, bit(geometry[4]) ? Sp2Bond.TOGETHER : Sp2Bond.OPPOSITE));
        }
        Set<Integer> centers = new HashSet<>();
        if (!fields[4].isEmpty()) for (String field : fields[4].split(";")) {
            int[] frame = tuple(field, 6);
            Integer[] neighbors = {getAtom(frame[1]), getAtom(frame[2]), getAtom(frame[3]), getAtom(frame[4])};
            if (Set.of(neighbors).size() != 4 || !centers.add(frame[0]))
                throw new IllegalArgumentException(name + ": invalid tetrahedral frame " + field);
            for (int neighbor : neighbors) bondBetween(frame[0], neighbor);
            configurations.add(new Tetrahedral<>(getAtom(frame[0]), neighbors,
                    bit(frame[5]) ? Tetrahedral.RIGHT : Tetrahedral.LEFT));
        }
        boolean bondTarget = fields[5].contains(":");
        int focus;
        if (bondTarget) {
            int[] endpoints = tuple(fields[5], 2);
            focus = bondBetween(endpoints[0], endpoints[1]);
            if (getBondOrder(focus) != 2 || !Set.of("E", "Z", "e", "z", "-").contains(fields[6]))
                throw new IllegalArgumentException(name + ": invalid bond target or expected letter");
        } else {
            focus = Integer.parseInt(fields[5]);
            if (!centers.contains(focus) || !Set.of("R", "S", "r", "s", "-").contains(fields[6]))
                throw new IllegalArgumentException(name + ": invalid atom target or expected letter");
        }
        new Labeller<Integer,Integer>().label(this, configurations);
        Object label = bondTarget ? getBondProp(focus, CIP_LABEL_KEY) : getAtomProp(focus, CIP_LABEL_KEY);
        String actual = label == null ? "-" : switch (label.toString()) {
            case "seqTrans" -> "e";
            case "seqCis" -> "z";
            default -> label.toString();
        };
        if (!fields[6].equals(actual))
            throw new AssertionError(name + ": expected " + fields[6] + ", got " + actual);
        if (fields.length == 8) {
            Set<Integer> checked = new HashSet<>();
            if (!bondTarget) checked.add(focus);
            for (String item : fields[7].split(",", -1)) {
                String[] entry = item.split(":", -1);
                if (entry.length != 2) throw new IllegalArgumentException(name + ": invalid atom reading " + item);
                int atom = Integer.parseInt(entry[0]);
                if (!centers.contains(atom) || !checked.add(atom) || !Set.of("R", "S", "r", "s", "-").contains(entry[1]))
                    throw new IllegalArgumentException(name + ": invalid atom reading " + item);
                Object assigned = getAtomProp(getAtom(atom), CIP_LABEL_KEY);
                String letter = assigned == null ? "-" : assigned.toString();
                if (!entry[1].equals(letter))
                    throw new AssertionError(name + ": atom " + atom + " expected " + entry[1] + ", got " + letter);
            }
        }
    }

    public static void main(String[] args) throws Exception {
        int records = 0;
        try (var input = new BufferedReader(new InputStreamReader(System.in))) {
            String line;
            while ((line = input.readLine()) != null) {
                String[] fields = line.split("\t", -1);
                if (fields.length != 7 && fields.length != 8) throw new IllegalArgumentException("Expected seven or eight TSV fields");
                new MixedRingOrderOracle(fields[0]).check(fields);
                records += fields.length == 8 ? 1 + fields[7].split(",").length : 1;
            }
        }
        if (records == 0) throw new IllegalArgumentException("Empty panel");
        System.out.println("Stock Centres 1.0 matched " + records + " supplied focus readings.");
    }
}
