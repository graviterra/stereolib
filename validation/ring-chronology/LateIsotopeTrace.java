package com.simolecule.centres;

import com.simolecule.centres.config.Configuration;
import com.simolecule.centres.config.Sp2Bond;
import com.simolecule.centres.config.Tetrahedral;
import com.simolecule.centres.rules.Priority;
import com.simolecule.centres.rules.SequenceRule;
import com.simolecule.centres.rules.Sort;
import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Collectors;
import org.openscience.cdk.interfaces.IAtom;
import org.openscience.cdk.interfaces.IAtomContainer;
import org.openscience.cdk.interfaces.IBond;
import org.openscience.cdk.interfaces.IChemObject;
import org.openscience.cdk.io.iterator.IteratingSDFReader;
import org.openscience.cdk.io.iterator.IteratingSMILESReader;
import org.openscience.cdk.silent.SilentChemObjectBuilder;

/** Record actual, unmarked primary-sort comparisons in the stock tetrahedral and Sp2Bond paths.
 * Argument: SDF. Stdin: one line per record, listing zero-based focus:left:right queries.
 * TSV: record, focus, left, right, descriptor, signed subrule results in stock order.
 * Positive values favor the requested left carrier. A pair must be compared directly
 * by insertion sort on the final primary pass.
 */
public final class LateIsotopeTrace {
    private static final class Query {
        final int focus, left, right;
        IChemObject target;
        final List<Integer> prefix = new ArrayList<>();

        Query(String token) {
            String[] parts = token.split(":", -1);
            if (parts.length != 3) throw new IllegalArgumentException("Expected focus:left:right");
            focus = Integer.parseInt(parts[0]);
            left = Integer.parseInt(parts[1]);
            right = Integer.parseInt(parts[2]);
            if (left == right) throw new IllegalArgumentException("Expected two distinct carriers");
        }
    }

    // Let the original subrules compare the live digraph, observing only direct calls made
    // by the primary insertion sort. Auxiliary labelling and reference-based sorts run stock.
    private static final class Observed extends SequenceRule<IAtom, IBond> {
        final SequenceRule<IAtom, IBond> original;
        final IAtomContainer mol;
        final List<Query> queries;

        Observed(SequenceRule<IAtom, IBond> original, IAtomContainer mol, List<Query> queries) {
            super(original.getMol());
            this.original = original;
            this.mol = mol;
            this.queries = queries;
            for (var q : queries) q.prefix.clear();
        }

        public int compare(Edge<IAtom, IBond> a, Edge<IAtom, IBond> b) { return original.compare(a, b); }
        public int getNumSubRules() { return original.getNumSubRules(); }
        public Sort<IAtom, IBond> getSorter() { return original.getSorter(); }

        public Priority sort(Node<IAtom, IBond> node, List<Edge<IAtom, IBond>> edges) {
            int focus = mol.indexOf(node.getAtom());
            var local = queries.stream().filter(q -> q.focus == focus).toList();
            if (local.isEmpty() || node.getDigraph().getRule6Ref() != null)
                return original.sort(node, edges);
            List<SequenceRule<IAtom, IBond>> observed = new ArrayList<>();
            for (var rule : original.getSorter().getRules()) {
                boolean first = observed.isEmpty();
                observed.add(new SequenceRule<IAtom, IBond>(original.getMol()) {
                    public int compare(Edge<IAtom, IBond> a, Edge<IAtom, IBond> b) {
                        return rule.compare(a, b);
                    }
                    public int getComparision(Edge<IAtom, IBond> a, Edge<IAtom, IBond> b, boolean deep) {
                        int value = rule.getComparision(a, b, deep);
                        if (!a.getEnd().isDuplicate() && !b.getEnd().isDuplicate()) {
                            int ia = mol.indexOf(a.getEnd().getAtom()), ib = mol.indexOf(b.getEnd().getAtom());
                            for (var q : local) {
                                boolean forward = ia == q.left && ib == q.right;
                                if (forward || (ia == q.right && ib == q.left)) {
                                    if (first) q.prefix.clear();
                                    q.prefix.add(forward ? value : -value);
                                }
                            }
                        }
                        return value;
                    }
                });
            }
            return new Sort<>(observed).prioritise(node, edges);
        }
    }

    private static void trace(IAtomContainer mol, int record, List<Query> queries) {
        CdkMol source = new CdkMol(mol);
        List<Configuration<IAtom, IBond>> configs = CdkLabeller.createConfigs(mol);
        for (var it = configs.listIterator(); it.hasNext();) {
            var config = it.next();
            IAtom[] foci = config.getFoci();
            var local = queries.stream().filter(q -> {
                for (var focus : foci) if (mol.indexOf(focus) == q.focus) return true;
                return false;
            }).toList();
            if (local.isEmpty()) continue;
            IChemObject target;
            if (config instanceof Tetrahedral) {
                target = foci[0];
                it.set(new Tetrahedral<>(foci[0], config.getCarriers(), config.getConfig()) {
                    public Descriptor label(SequenceRule<IAtom, IBond> rules) {
                        return super.label(new Observed(rules, mol, local));
                    }
                });
            } else if (config instanceof Sp2Bond) {
                IBond axis = mol.getBond(foci[0], foci[1]);
                target = axis;
                it.set(new Sp2Bond<>(axis, foci, config.getCarriers(), config.getConfig()) {
                    public Descriptor label(SequenceRule<IAtom, IBond> rules) {
                        return super.label(new Observed(rules, mol, local));
                    }
                });
            } else throw new IllegalArgumentException("Expected tetrahedral or double-bond focus");
            for (var q : local) {
                if (q.target != null) throw new IllegalArgumentException("Ambiguous focus " + q.focus);
                q.target = target;
            }
        }
        new Labeller<IAtom, IBond>().label(source, configs);
        for (var q : queries) {
            if (q.target == null || q.prefix.isEmpty())
                throw new IllegalArgumentException("No direct comparison in record " + record
                        + " for " + q.focus + ":" + q.left + ":" + q.right);
            Descriptor descriptor = q.target.getProperty(BaseMol.CIP_LABEL_KEY);
            String prefix = q.prefix.stream().map(Object::toString).collect(Collectors.joining(","));
            System.out.printf("%d\t%d\t%d\t%d\t%s\t%s%n", record, q.focus, q.left, q.right,
                    descriptor == null ? "-" : descriptor, prefix);
        }
    }

    public static void main(String[] args) throws Exception {
        if (args.length != 1) throw new IllegalArgumentException("Expected structure path");
        var input = new BufferedReader(new InputStreamReader(System.in));
        Path path = Path.of(args[0]);
        var builder = SilentChemObjectBuilder.getInstance();
        try (var stream = Files.newInputStream(path);
             var records = path.toString().endsWith(".smi")
                     ? new IteratingSMILESReader(stream, builder)
                     : new IteratingSDFReader(stream, builder, true)) {
            for (int i = 0; records.hasNext(); i++) {
                String line = input.readLine();
                if (line == null) throw new IllegalArgumentException("Missing query for record " + i);
                List<Query> queries = new ArrayList<>();
                for (String token : line.strip().split("\\s+")) queries.add(new Query(token));
                trace(records.next(), i, queries);
            }
            if (input.readLine() != null) throw new IllegalArgumentException("Extra query lines");
        }
    }
}
