// Test a CDK SMARTS text round trip on cyclododeca-1,5,9-triene.
// java -cp /path/to/cdk-2.14.1.jar CheckTrieneSmarts.java [--export DIR]
// Release jar SHA-256: 9b7b9b6b64b7cb0aeb9475ac3584a7ce4226fd922a9ebe8ba3da7b7653af2985
//
// The target universe consists of the twelve-carbon ring in the indexed walk
// below. A SMARTS substructure match on another graph has wider scope. Partial
// targets test CDK's matching behavior; a missing assignment is not an E/Z
// wildcard of the query. Neither atom labels nor candidate names are matched.

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Set;

import org.openscience.cdk.CDK;
import org.openscience.cdk.interfaces.IAtomContainer;
import org.openscience.cdk.interfaces.IDoubleBondStereochemistry;
import org.openscience.cdk.silent.SilentChemObjectBuilder;
import org.openscience.cdk.smarts.Smarts;
import org.openscience.cdk.smarts.SmartsPattern;
import org.openscience.cdk.smiles.SmilesParser;

public class CheckTrieneSmarts {
    static final List<String> ALTERNATIVES = List.of("EEZ", "EZE", "ZEE", "ZZZ");
    static final String SCAFFOLD = "C1C=CCCC=CCCC=CC1";

    static void require(boolean condition, String message) {
        if (!condition) throw new IllegalStateException(message);
    }

    // The E/Z reference atoms are the two carbon shoulders; the other ligand
    // on either end of each alkene is hydrogen. Removing the closure opens
    // only the 12-to-1 single bond, outside all three stereo neighborhoods.
    static String traversal(String word, boolean cyclic) {
        StringBuilder smiles = new StringBuilder(cyclic ? "C1" : "C");
        for (int i = 0; i < 3; i++) {
            if (i > 0) smiles.append('C');
            smiles.append(switch (word.charAt(i)) {
                case 'E' -> "/C=C/C";
                case 'Z' -> "/C=C\\C";
                case '?' -> "C=CC";
                default -> throw new IllegalArgumentException(word);
            });
        }
        if (cyclic) smiles.append('1');
        return smiles.toString();
    }

    static String recursiveQuery(boolean cyclicAlternatives) {
        var alternatives = ALTERNATIVES.stream()
            .map(word -> "$(" + traversal(word, cyclicAlternatives) + ")").toList();
        String root = "[" + String.join(",", alternatives) + "]";
        return cyclicAlternatives ? root : root + SCAFFOLD.substring(1);
    }

    static String indexedReading(IAtomContainer mol) {
        require(mol.getAtomCount() == 12 && mol.getBondCount() == 12, "unexpected target graph");
        char[] letters = {'?', '?', '?'};
        for (var stereo : mol.stereoElements()) {
            if (!(stereo instanceof IDoubleBondStereochemistry ez))
                throw new IllegalStateException("unexpected stereo element");
            var centralBond = ez.getStereoBond();
            int a = mol.indexOf(centralBond.getBegin());
            int b = mol.indexOf(centralBond.getEnd());
            int start = Math.min(a, b);
            require(Math.abs(a - b) == 1 && Set.of(1, 5, 9).contains(start), "wrong stereo site");
            letters[start / 4] = switch (ez.getStereo()) {
                case TOGETHER -> 'Z';
                case OPPOSITE -> 'E';
            };
        }
        return new String(letters);
    }

    record Query(String label, String text, SmartsPattern matcher) {
        Query(String label, String text) {
            this(label, text, SmartsPattern.create(text, SilentChemObjectBuilder.getInstance()));
        }
    }

    static List<Query> roundTrip(String name, String input, Path destination) throws Exception {
        var builder = SilentChemObjectBuilder.getInstance();
        var query = builder.newAtomContainer();
        require(Smarts.parse(query, input), "CDK could not parse " + name);
        String generated = Smarts.generate(query);
        if (destination != null) {
            Files.writeString(destination.resolve(name + "-input.smarts"), input + "\n");
            Files.writeString(destination.resolve(name + "-generated.smarts"), generated + "\n");
        }
        return List.of(new Query(name + "_input", input), new Query(name + "_generated", generated));
    }

    public static void main(String[] args) throws Exception {
        if (!(args.length == 0 || (args.length == 2 && args[0].equals("--export"))))
            throw new IllegalArgumentException("Usage: CheckTrieneSmarts.java [--export DIR]");
        Path destination = args.length == 0 ? null : Files.createDirectories(Path.of(args[1]));
        var parser = new SmilesParser(SilentChemObjectBuilder.getInstance());
        List<Query> queries = new ArrayList<>();
        queries.addAll(roundTrip("path-alternatives", recursiveQuery(false), destination));
        queries.addAll(roundTrip("cyclic-alternatives", recursiveQuery(true), destination));
        queries.add(new Query("scaffold", SCAFFOLD));
        queries.add(new Query("all_Z", traversal("ZZZ", true)));

        var table = new ArrayList<String>();
        table.add("word\tsmiles\t" + String.join("\t", queries.stream().map(Query::label).toList()));
        int[] matches = new int[queries.size()];
        char[] symbols = {'E', 'Z', '?'};
        for (char a : symbols) for (char b : symbols) for (char c : symbols) {
            String word = new String(new char[]{a, b, c});
            String smiles = traversal(word, true);
            var target = parser.parseSmiles(smiles);
            require(indexedReading(target).equals(word), "target decoding error: " + word);
            boolean even = ALTERNATIVES.contains(word);
            long missing = word.chars().filter(letter -> letter == '?').count();
            // The generated cyclic control admits all complete words and every
            // one-missing target in this panel. This is a version-specific loss.
            boolean[] expected = {even, even, even, missing <= 1, true, word.equals("ZZZ")};
            StringBuilder row = new StringBuilder(word).append('\t').append(smiles);
            for (int i = 0; i < queries.size(); i++) {
                Query q = queries.get(i);
                boolean hit = q.matcher.matches(target);
                require(hit == expected[i], q.label + " on " + word + ": " + hit);
                if (hit) matches[i]++;
                row.append('\t').append(hit ? 1 : 0);
            }
            table.add(row.toString());
        }

        // The same ZZZ path exists in an open chain; the outer ring predicate
        // of the durable query must reject it on both sides of the round trip.
        var openChain = parser.parseSmiles(traversal("ZZZ", false));
        require(new Query("path", traversal("ZZZ", false)).matcher.matches(openChain), "open-chain control");
        for (var q : queries) require(!q.matcher.matches(openChain), "missing ring test: " + q.label);
        int[] expectedTotals = {4, 4, 4, 20, 27, 1};
        require(Arrays.equals(matches, expectedTotals), "unexpected totals: " + Arrays.toString(matches));
        if (destination != null) Files.write(destination.resolve("cdk-match-matrix.tsv"), table);
        System.out.println("CDK " + CDK.getVersion() + ", 27 indexed triene targets and one open-chain control.");
        System.out.println("Path alternatives + cyclic scaffold, input and regenerated: EEZ EZE ZEE ZZZ.");
        System.out.println("Cyclic recursive control, input: 4/27. Regenerated: 20/27 "
            + "(all eight complete, twelve with one missing assignment).");
        System.out.println("Scaffold and all-Z controls: " + matches[4] + "/27 and " + matches[5] + "/27.");
    }
}
