import TetraStereo.Combinatorics.UniversalMolClarFlowsExact

/-! # The 50-site incidence-column upper bound

Each unordered choice costs the sum of powers of three attached
to its endpoints. A pair of perfect matchings always pays exactly
twice the total vertex weight. The sparse sweep counts all words
paying this amount. The upper bound only needs the injection into
those words. The reverse direction for duplicate-free rows follows
separately from the no-carry lemma and Hall’s theorem. See
Flows.cardinality and Flows.exact50.
-/
namespace TetraStereo.Clar.Patch50

theorem double_bound : Nat.card (Columns.Double G.edge) ≤ 90086 :=
  (Flows.double_bound G Flows.baseThree).trans_eq Flows.checked50

assert_kernel_only double_bound
end TetraStereo.Clar.Patch50
