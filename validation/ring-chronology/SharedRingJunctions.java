package com.simolecule.centres;

import com.simolecule.centres.config.Sp2Bond;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import org.openscience.cdk.interfaces.IAtom;
import org.openscience.cdk.interfaces.IAtomContainer;
import org.openscience.cdk.interfaces.IBond;
import org.openscience.cdk.io.iterator.IteratingSDFReader;
import org.openscience.cdk.io.iterator.IteratingSMILESReader;
import org.openscience.cdk.silent.SilentChemObjectBuilder;

/** Read both paths round each even ring on the retained, fully labelled alkene digraph.
 * Each side is specified by carrier,Q,A,U...,Z,V...,B in physical, zero-based atom order.
 * The two chains of methylenes U and V have equal lengths. Each path ends at the duplicate of Q after visiting Z.
 */
public final class SharedRingJunctions {
    private static Node<IAtom, IBond> outward(Node<IAtom, IBond> parent, IAtom atom, boolean copy) {
        var hits = parent.getEdges().stream().filter(e -> e.isBeg(parent)
                && e.getEnd().getAtom() == atom && e.getEnd().isDuplicate() == copy).toList();
        if (hits.size() != 1) throw new IllegalStateException("Expected one outward occurrence");
        return hits.get(0).getEnd();
    }

    private static String arm(IAtomContainer mol, Node<IAtom, IBond> focus, int[] atoms) {
        if (atoms.length < 5 || atoms.length % 2 != 1)
            throw new IllegalArgumentException("Expected a carrier and an even ring");
        int last = atoms.length - 1;
        int junction = (last + 2) / 2;
        var carrier = outward(focus, mol.getAtom(atoms[0]), false);
        var fork = outward(carrier, mol.getAtom(atoms[1]), false);
        List<String> row = new ArrayList<>();
        row.add(String.valueOf(carrier.getAux()));
        row.add(String.valueOf(fork.getAux()));
        Node<IAtom, IBond> previousJoin = null;
        for (boolean reverse : List.of(false, true)) {
            var node = fork;
            for (int pos = 2; pos <= last; pos++) {
                int i = reverse ? last + 2 - pos : pos;
                node = outward(node, mol.getAtom(atoms[i]), false);
                if (i == 2 || i == junction || i == last) row.add(String.valueOf(node.getAux()));
                if (i == junction) {
                    if (node == previousJoin) throw new IllegalStateException("Shared occurrence");
                    previousJoin = node;
                }
            }
            var copy = outward(node, mol.getAtom(atoms[1]), true);
            if (!copy.isTerminal() || !copy.isSet(Node.RING_DUPLICATE))
                throw new IllegalStateException("Expected terminal ring closure");
        }
        return String.join(",", row);
    }

    private static void measure(IAtomContainer mol, int focusId, int[][] arms) {
        var configs = CdkLabeller.createConfigs(mol);
        var alkenes = configs.stream().filter(c -> c instanceof Sp2Bond).toList();
        if (alkenes.size() != 1) throw new IllegalArgumentException("Expected one configured alkene");
        new Labeller<IAtom, IBond>().label(new CdkMol(mol), configs);
        var alkene = alkenes.get(0);
        var ends = alkene.getFoci();
        Descriptor descriptor = mol.getBond(ends[0], ends[1]).getProperty(BaseMol.CIP_LABEL_KEY);
        if (descriptor == null) throw new IllegalStateException("Unassigned alkene");
        var graph = alkene.getDigraph();
        var root = graph.getRoot();
        if (root.getAtom() != mol.getAtom(focusId)) {
            graph.changeRoot(root);
            root = outward(root, mol.getAtom(focusId), false);
        }
        graph.changeRoot(root);
        System.out.println(String.join("\t", mol.getTitle(), descriptor.toString(),
                                      arm(mol, root, arms[0]), arm(mol, root, arms[1])));
    }

    public static void main(String[] args) throws Exception {
        if (args.length != 4) throw new IllegalArgumentException("Expected structures focus left right");
        Path path = Path.of(args[0]);
        int focus = Integer.parseInt(args[1]);
        int[][] arms = Arrays.stream(args, 2, 4).map(s -> Arrays.stream(s.split(","))
                .mapToInt(Integer::parseInt).toArray()).toArray(int[][]::new);
        var builder = SilentChemObjectBuilder.getInstance();
        try (var input = Files.newInputStream(path);
             var records = path.toString().endsWith(".smi") ? new IteratingSMILESReader(input, builder)
                                                            : new IteratingSDFReader(input, builder, true)) {
            while (records.hasNext()) measure(records.next(), focus, arms);
        }
    }
}
