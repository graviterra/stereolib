package com.simolecule.centres;

import com.simolecule.centres.config.Configuration;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.rules.Priority;
import com.simolecule.centres.rules.Rule4a;
import com.simolecule.centres.rules.SequenceRule;
import com.simolecule.centres.rules.Sort;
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

/** Read the two class rows on the live Sp2Bond digraph, rooted at the branched end.
 * Columns per side: actual node auxiliaries in the supplied constitutional order and the
 * shallow and complete Rule 4a child orders. The optional --with-parents flag
 * appends the left carrier, left fork, right carrier and right fork auxiliaries.
 * All physical atom indices are zero based.
 */
public final class UnmarkedForkRows {
    private static Node<IAtom, IBond> outward(Node<IAtom, IBond> parent, IAtom atom) {
        var hits = parent.getEdges().stream().filter(e -> e.isBeg(parent)
                && !e.getEnd().isDuplicate() && e.getEnd().getAtom() == atom).toList();
        if (hits.size() != 1) throw new IllegalStateException("Expected one real outward occurrence");
        return hits.get(0).getEnd();
    }

    private static String childOrder(Node<IAtom, IBond> fork, IAtomContainer mol,
                                     SequenceRule<IAtom, IBond> rule, boolean deep) {
        var copy = new ArrayList<>(fork.getEdges());
        rule.sort(fork, copy, deep);
        return String.join(",", copy.stream().filter(e -> e.isBeg(fork)
                        && mol.indexOf(e.getEnd().getAtom()) >= 0
                        && e.getEnd().getAtom().getAtomicNumber() == 6)
                .map(e -> Integer.toString(mol.indexOf(e.getEnd().getAtom()))).toList());
    }

    private static String row(Node<IAtom, IBond> focus, IAtomContainer mol, int[] path,
                              SequenceRule<IAtom, IBond> rule) {
        var carrier = outward(focus, mol.getAtom(path[0]));
        var fork = outward(carrier, mol.getAtom(path[1]));
        var auxiliaries = Arrays.stream(path, 2, path.length)
                .mapToObj(i -> String.valueOf(outward(fork, mol.getAtom(i)).getAux())).toList();
        return String.join(",", auxiliaries) + "\t" + childOrder(fork, mol, rule, false)
                + "\t" + childOrder(fork, mol, rule, true);
    }

    private static String parentAux(Node<IAtom, IBond> focus, IAtomContainer mol, int[] path) {
        var carrier = outward(focus, mol.getAtom(path[0]));
        var fork = outward(carrier, mol.getAtom(path[1]));
        return String.valueOf(carrier.getAux()) + "\t" + String.valueOf(fork.getAux());
    }

    private static void measure(IAtomContainer mol, int focus, int[][] paths, boolean withParents) {
        var source = new CdkMol(mol);
        List<Configuration<IAtom, IBond>> configs = CdkLabeller.createConfigs(mol);
        var observations = new ArrayList<String>();
        IBond target = null;
        for (var it = configs.listIterator(); it.hasNext();) {
            var conf = it.next();
            if (!(conf instanceof Sp2Bond)) continue;
            if (target != null) throw new IllegalArgumentException("Expected one configured C=C");
            var foci = conf.getFoci();
            var bond = mol.getBond(foci[0], foci[1]);
            target = bond;
            it.set(new Sp2Bond<>(bond, foci, conf.getCarriers(), conf.getConfig()) {
                @Override public Descriptor label(SequenceRule<IAtom, IBond> rules) {
                    return super.label(new SequenceRule<>(rules.getMol()) {
                        public int compare(Edge<IAtom, IBond> a, Edge<IAtom, IBond> b) { return rules.compare(a,b); }
                        public int getNumSubRules() { return rules.getNumSubRules(); }
                        public Sort<IAtom, IBond> getSorter() { return rules.getSorter(); }
                        public Priority sort(Node<IAtom, IBond> node, List<Edge<IAtom, IBond>> edges) {
                            var result = rules.sort(node, edges);
                            var stages = rules.getSorter().getRules();
                            if (node.getAtom() == mol.getAtom(focus) && stages.size() > 4
                                    && node.getDigraph().getRule6Ref() == null) {
                                var rule = stages.get(4);
                                if (!(rule instanceof Rule4a)) throw new IllegalStateException("Expected Rule 4a");
                                String rows = row(node, mol, paths[0], rule) + "\t" + row(node, mol, paths[1], rule);
                                if (withParents) rows += "\t" + parentAux(node, mol, paths[0])
                                                     + "\t" + parentAux(node, mol, paths[1]);
                                observations.add(rows);
                            }
                            return result;
                        }
                    });
                }
            });
        }
        new Labeller<IAtom, IBond>().label(source, configs);
        if (target == null || observations.size() != 1) throw new IllegalStateException("Missing or repeated primary pass");
        Descriptor result = target.getProperty(BaseMol.CIP_LABEL_KEY);
        System.out.println(mol.getTitle() + "\t" + result + "\t" + observations.get(0));
    }

    public static void main(String[] args) throws Exception {
        boolean withParents = args.length == 5 && args[4].equals("--with-parents");
        if (args.length != 4 && !withParents)
            throw new IllegalArgumentException("Expected input focus leftPath rightPath [--with-parents]");
        int[][] paths = Arrays.stream(args,2,4).map(s -> Arrays.stream(s.split(",")).mapToInt(Integer::parseInt).toArray())
                              .toArray(int[][]::new);
        Path input = Path.of(args[0]);
        int focus = Integer.parseInt(args[1]);
        var builder = SilentChemObjectBuilder.getInstance();
        try (var stream = Files.newInputStream(input);
             var it = input.toString().endsWith(".smi")
                     ? new IteratingSMILESReader(stream, builder)
                     : new IteratingSDFReader(stream, builder, true)) {
            while (it.hasNext()) measure(it.next(), focus, paths, withParents);
        }
    }
}
