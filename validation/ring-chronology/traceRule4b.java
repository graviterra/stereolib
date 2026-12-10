import com.sun.jdi.*;
import com.sun.jdi.connect.LaunchingConnector;
import com.sun.jdi.event.*;
import com.sun.jdi.request.*;
import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.security.MessageDigest;
import java.util.*;

// Run: java --add-modules jdk.jdi traceRule4b.java centres-1.0.jar classes frames.tsv
// Compile the unchanged CentresProbe.java and MixedRingOrderOracle.java into
// classes first, with the pinned jar on javac's classpath. frames.tsv is the
// reference-population replay's stock-input TSV. Bytecode offsets below index
// only the SHA-256-pinned Rule4b.class; javap -p -c -l can display them.
// JDK 17+, no third-party debugger. Read fields and local variables in the
// stopped VM without invoking target methods, changing classes or assignments.
class traceRule4b {
    static final List<String> trace = new ArrayList<>();
    static void record(String line) { trace.add(line); }

    static final String RULE = "com.simolecule.centres.rules.Rule4b";
    static final String JAR_SHA = "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd";
    static final String ROW_SHA = "1e80c2c6f89718a7be860c3da023f7fc88e638e6025882db5f44b40e94374789";
    static final String ID = "majority-count-swap0-mirror0-cis1";

    static Value field(Value value, String name) {
        ObjectReference obj = (ObjectReference)value;
        return obj.getValue(obj.referenceType().fieldByName(name));
    }
    static Value local(StackFrame frame, String name) throws Exception {
        return frame.getValue(frame.visibleVariableByName(name));
    }
    static int integer(Value value) { return ((IntegerValue)value).value(); }
    static int atom(Value node) { return integer(field(field(node, "atom"), "value")); }
    static int end(StackFrame frame, String name) throws Exception {
        return atom(field(local(frame, name), "end"));
    }
    static String descriptor(Value value) {
        return value == null ? "-" : ((StringReference)field(value, "name")).value();
    }
    static List<Value> arrayList(Value list) {
        int size = integer(field(list, "size"));
        return ((ArrayReference)field(list, "elementData")).getValues(0, size);
    }
    static List<String> descriptors(Value list) {
        return arrayList(list).stream().map(traceRule4b::descriptor).toList();
    }
    static List<List<String>> pairLists(StackFrame frame, String name) throws Exception {
        return arrayList(local(frame, name)).stream()
            .map(list -> descriptors(field(list, "descriptors"))).toList();
    }
    static String digest(byte[] bytes) throws Exception {
        return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes));
    }
    static void require(boolean test, String message) {
        if (!test) throw new IllegalStateException(message);
    }
    static void breakAt(ReferenceType type, String name, int... indices) {
        Method method = type.methodsByName(name).stream().filter(m -> !m.isBridge())
            .findFirst().orElseThrow();
        for (int index : indices) {
            BreakpointRequest req = type.virtualMachine().eventRequestManager()
                .createBreakpointRequest(method.locationOfCodeIndex(index));
            req.enable();
        }
    }
    static void inspect(BreakpointEvent event) throws Exception {
        List<StackFrame> stack = event.thread().frames();
        StackFrame outer = null;
        for (StackFrame f : stack) {
            Location loc = f.location();
            if (loc.declaringType().name().equals(RULE) && loc.method().name().equals("compare")
                    && !loc.method().isBridge() && loc.codeIndex() >= 159) {
                outer = f;
                break;
            }
        }
        if (outer == null || atom(field(local(outer, "a"), "beg")) != 3) return;
        int a = end(outer, "a"), b = end(outer, "b");
        if (!((a == 4 && b == 48) || (a == 48 && b == 4))) return;
        StackFrame frame = stack.get(0);
        String method = frame.location().method().name();
        long pc = frame.location().codeIndex();
        if (method.equals("getReference")) {
            int source = atom(local(stack.get(1), "node"));
            record(String.format("getReference@%d arm=%d R=%s S=%s references=%s", pc, source,
                    local(frame, "right"), local(frame, "left"), descriptors(local(frame, "result"))));
        } else if (method.equals("comparePairs")) {
            record(String.format("comparePairs@%d operandAtoms=%d,%d refs=%s,%s decidingAtoms=%d,%d hands=%s,%s return=%d",
                    pc, a, b, descriptor(local(frame,"refA")), descriptor(local(frame,"refB")),
                    atom(local(frame,"aNode")), atom(local(frame,"bNode")),
                    descriptor(local(frame,"desA")), descriptor(local(frame,"desB")),
                    pc == 136 ? 1 : -1));
        } else if (pc == 186 || pc == 388 || pc == 419) {
            String info = String.format("compare@%d operandAtoms=%d,%d lists=%s | %s", pc, a, b,
                    pairLists(frame, "list1"), pairLists(frame, "list2"));
            record(pc == 419 ? info + " return=" + local(frame, "cmp") : info);
        } else {
            record(pc == 222 ? "compare@222 left-size-one branch" : "compare@261 ireturn comparePairs result");
        }
    }
    public static void main(String[] args) throws Exception {
        if (args.length != 3) throw new IllegalArgumentException("centres-1.0.jar adapter-class-directory frames.tsv");
        Path jar = Path.of(args[0]).toRealPath();
        require(digest(Files.readAllBytes(jar)).equals(JAR_SHA), "Unexpected stock jar");
        String row = Files.readAllLines(Path.of(args[2])).stream()
            .filter(s -> s.startsWith(ID + "\t")).findFirst().orElseThrow() + "\n";
        byte[] input = row.getBytes(StandardCharsets.UTF_8);
        require(digest(input).equals(ROW_SHA), "Unexpected physical frame or expected label");
        LaunchingConnector connector = Bootstrap.virtualMachineManager().defaultConnector();
        var options = connector.defaultArguments();
        options.get("main").setValue("MixedRingOrderOracle");
        options.get("options").setValue("-cp \"" + jar + File.pathSeparator
                + Path.of(args[1]).toRealPath() + "\"");
        VirtualMachine vm = connector.launch(options);
        ClassPrepareRequest req = vm.eventRequestManager().createClassPrepareRequest();
        req.addClassFilter(RULE);
        req.enable();
        Process target = vm.process();
        try (var stream = target.getOutputStream()) { stream.write(input); }
        boolean finished = false;
        while (!finished) {
            EventSet events = vm.eventQueue().remove(30000);
            require(events != null, "Debugger timed out");
            for (Event event : events) {
                if (event instanceof ClassPrepareEvent ready) {
                    ReferenceType type = ready.referenceType();
                    breakAt(type, "getReference", 133, 151, 173);
                    breakAt(type, "compare", 186, 222, 261, 388, 419);
                    breakAt(type, "comparePairs", 136, 151);
                } else if (event instanceof BreakpointEvent hit) inspect(hit);
                else if (event instanceof VMDisconnectEvent) finished = true;
            }
            events.resume();
        }
        require(target.waitFor() == 0, new String(target.getErrorStream().readAllBytes(), StandardCharsets.UTF_8));
        for (String line : trace) System.out.println(line);
        List<String> expected = List.of(
            "getReference@133 arm=4 R=8 S=4 references=[R]",
            "getReference@173 arm=48 R=6 S=6 references=[R, S]",
            "compare@186 operandAtoms=4,48 lists=[[R]] | [[R], [S]]",
            "compare@222 left-size-one branch",
            "comparePairs@151 operandAtoms=4,48 refs=R,R decidingAtoms=13,57 hands=S,R return=-1",
            "compare@261 ireturn comparePairs result");
        require(trace.equals(expected), "Trace differs from the observed stock decision");
        String checked = new String(target.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
        require(checked.strip().equals("Stock Centres 1.0 matched 1 supplied focus readings."),
                "Unverified adapter result: " + checked);
        System.out.print(checked);
    }
}
