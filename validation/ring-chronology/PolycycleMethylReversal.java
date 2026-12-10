/** Check the two original arms by stock Centres 1.0 Rule 1a, rooted at the focus. */
public final class PolycycleMethylReversal {
    static void verify(int k, boolean control, boolean saturated) {
        var mol = new PolycycleAlkenePriorities.Mol();
        for (int i = 0; i < 18; i++) mol.atom(6);
        mol.link(0, 1, saturated ? 1 : 2);
        int[][] edges = {
            {1,3}, {3,2}, {5,6}, {6,7}, {7,5}, {control ? 5 : 6,8}, {6,9},
            {7,10}, {3,11}, {3,12}, {2,4}, {4,13}, {4,14}, {14,15}, {14,16}, {14,17}
        };
        for (int[] e : edges) mol.link(e[0], e[1], 1);
        int[] arms = {2, 5};
        for (int i = 0; i < arms.length; i++) {
            int tip = arms[i], last = 0;
            for (int j = 0; j < k; j++) {
                last = mol.attach(last, 6);
                if (j == 0) arms[i] = last;
            }
            mol.link(last, tip, 1);
        }
        if (saturated) {
            mol.attach(0, 6);
            mol.attach(1, 6);
        }
        mol.hydrogens();
        int sign = PolycycleAlkenePriorities.oracle(mol, 0, arms[0], arms[1], false);
        if (sign != (saturated && !control ? 1 : -1))
            throw new AssertionError("k=" + k + " control=" + control + " saturated=" + saturated);
    }
    public static void main(String[] args) {
        for (int k : new int[]{0,1,2,3,4,5,6,7,8,9,10,11,12,20})
            for (boolean control : new boolean[]{false,true})
                for (boolean saturated : new boolean[]{false,true}) verify(k, control, saturated);
        System.out.println("56 fresh-root stock Rule 1a winners verified.");
    }
}
