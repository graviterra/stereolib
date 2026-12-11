import com.simolecule.centres.CdkMol;
import com.simolecule.centres.Descriptor;
import com.simolecule.centres.Digraph;
import com.simolecule.centres.Node;
import com.simolecule.centres.config.Tetrahedral;
import com.simolecule.centres.rules.*;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import javax.vecmath.Vector3d;
import org.openscience.cdk.interfaces.IAtom;
import org.openscience.cdk.interfaces.IAtomContainer;
import org.openscience.cdk.interfaces.IBond;
import org.openscience.cdk.io.iterator.IteratingSDFReader;
import org.openscience.cdk.silent.SilentChemObjectBuilder;

/**
 * Restricted, partial-installation experiment on explicit-H, three-dimensional
 * cage records. Arguments: SDF, zero-based record number, then zero-based
 * focus:expected-letter entries, e.g. dodecahedranes.sdf 1 8:r 17:s.
 * Every sequence rule and each rerooting operation comes from Centres 1.0.
 */
public final class CageEntryAuxiliaries {
    private static Tetrahedral<IAtom,IBond> frame(IAtomContainer mol, IAtom carbon) {
        List<IAtom> ports = mol.getConnectedAtomsList(carbon);
        if (carbon.getAtomicNumber() != 6 || ports.size() != 4 ||
            ports.stream().filter(a -> a.getAtomicNumber() == 1).count() != 1 ||
            ports.stream().filter(a -> a.getAtomicNumber() == 6).count() != 3)
            throw new IllegalArgumentException("Expected CH with three explicit carbon neighbours");
        // The ordered tetrahedron volume is negative for a clockwise 1-2-3
        // sequence viewed with ligand 4 pointing away (right-handed axes).
        if (ports.stream().anyMatch(a -> a.getPoint3d() == null))
            throw new IllegalArgumentException("Missing three-dimensional carrier coordinates");
        Vector3d[] rays = new Vector3d[3];
        for (int i = 0; i < 3; i++) {
            rays[i] = new Vector3d();
            rays[i].sub(ports.get(i).getPoint3d(), ports.get(3).getPoint3d());
        }
        Vector3d normal = new Vector3d();
        normal.cross(rays[0], rays[1]);
        double volume = normal.dot(rays[2]);
        if (!Double.isFinite(volume) || Math.abs(volume) < 1e-8)
            throw new IllegalArgumentException("Degenerate tetrahedral frame at " + mol.indexOf(carbon));
        int config = volume < 0 ? Tetrahedral.RIGHT : Tetrahedral.LEFT;
        return new Tetrahedral<>(carbon, ports.toArray(new IAtom[4]), config);
    }

    @SuppressWarnings("unchecked") // The release's constructor accepts generic varargs.
    private static void examine(IAtomContainer mol, int focus, Descriptor expected) {
        CdkMol source = new CdkMol(mol);
        IAtom center = mol.getAtom(focus);
        Digraph<IAtom,IBond> graph = new Digraph<>(source);
        Node<IAtom,IBond> root = graph.init(center);
        var primary = frame(mol, center);
        var rules = new Rules<IAtom,IBond>(new Rule1a<>(source), new Rule1b<>(source), new Rule2<>(source));
        var edges = new ArrayList<>(root.getEdges());
        rules.sort(root, edges);
        var groups = rules.getSorter().getGroups(edges);
        var pairs = groups.stream().filter(g -> g.size() == 2).toList();
        if (groups.size() != 3 || pairs.size() != 1)
            throw new IllegalArgumentException("Expected exactly one carbon pair at " + focus);
        var a = pairs.get(0).get(0).getEnd();
        var b = pairs.get(0).get(1).getEnd();
        if (a.isDuplicate() || b.isDuplicate()) throw new AssertionError("Nonphysical carrier");

        // label(node, graph, rules) reroots this same digraph. Read both hands
        // before installing either, then restore the construction root.
        Descriptor left = frame(mol, a.getAtom()).label(a, graph, rules);
        Descriptor right = frame(mol, b.getAtom()).label(b, graph, rules);
        if (!((left == Descriptor.R && right == Descriptor.S) ||
              (left == Descriptor.S && right == Descriptor.R)))
            throw new AssertionError("Expected opposite strict entry hands, got " + left + "/" + right);
        graph.changeRoot(root);
        a.setAux(left);
        b.setAux(right);
        rules.add(new Rule3<>(source));
        rules.add(new Rule4a<>(source));
        rules.add(new Rule4b<>(source));
        rules.add(new Rule4c<>(source));
        Descriptor before = primary.label(root, graph, rules);
        if (before != Descriptor.Unknown)
            throw new AssertionError("Target resolved before Rule 5 at " + focus + ": " + before);
        rules.add(new Rule5New<>(source));
        Descriptor after = primary.label(root, graph, rules);
        if (after != expected)
            throw new AssertionError("Expected " + expected + " at " + focus + ", got " + after);
        // Withhold the two entries on the same graph and repeat the final
        // comparison, to distinguish the intervention from simply adding Rule 5.
        a.setAux(null);
        b.setAux(null);
        if (primary.label(root, graph, rules) != Descriptor.Unknown)
            throw new AssertionError("Rule 5 resolved the focus without the two entry auxiliaries");
        System.out.printf("%s\t%d\t%d\t%s\t%d\t%s\t%s\t%s%n", mol.getTitle(), focus,
                mol.indexOf(a.getAtom()), left, mol.indexOf(b.getAtom()), right, before, after);
    }

    public static void main(String[] args) throws Exception {
        if (args.length < 3)
            throw new IllegalArgumentException("Expected SDF, zero-based record, and focus:r or focus:s");
        int record = Integer.parseInt(args[1]);
        try (var stream = Files.newInputStream(Path.of(args[0]));
             var records = new IteratingSDFReader(stream, SilentChemObjectBuilder.getInstance())) {
            for (int i = 0; records.hasNext(); i++) {
                var mol = records.next();
                if (i != record) continue;
                for (var edge : mol.bonds())
                    if (edge.getOrder() != IBond.Order.SINGLE)
                        throw new IllegalArgumentException("Expected single cage bonds");
                System.out.println("record\tfocus\tentry_a\thand_a\tentry_b\thand_b\tthrough_4c\tthrough_5");
                for (int j = 2; j < args.length; j++) {
                    String[] entry = args[j].split(":", -1);
                    if (entry.length != 2 || !(entry[1].equals("r") || entry[1].equals("s")))
                        throw new IllegalArgumentException("Expected focus:r or focus:s");
                    examine(mol, Integer.parseInt(entry[0]), Descriptor.valueOf(entry[1]));
                }
                return;
            }
        }
        throw new IllegalArgumentException("No SDF record " + record);
    }
}
