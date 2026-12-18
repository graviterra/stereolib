import TetraStereo.Combinatorics.UniversalMolClarTorCostJoint

/-! # Exact rank-sensitive physical partial-trace orders

Both budgeted ranks and the target restriction refer to the
physical density matrix. The rival in this file is any other
density matrix of the code, with no rank restriction.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Spectral (reMatrix IsReal)
variable {h r s m : ℕ}

theorem code_marginals (P : Op h → Prop) :
    CodeStrict (marginals h m) P ↔ CodeStrict (joint h m (50*h)) P := by
  constructor
  · exact fun e M N a b u v p d => e M N a b u v p ((marginals_joint a.1 b.1).mpr d)
  · exact fun e M N a b u v p d => e M N a b u v p ((marginals_joint a.1 b.1).mp d)

theorem marginal_ranks (hr : 1 ≤ r) (hs : 1 ≤ s) :
    CodeStrict (marginals h m) (fun M => M.rank ≤ r ∧ (reMatrix M).rank ≤ s) ↔
      3*h + min h (min (1 + Nat.log 2 r) (aligned h s)) ≤ m := by
  rw [code_marginals,joint_ranks hr hs,and_iff_left (by omega)]
  rfl

theorem marginal_real (hr : 1 ≤ r) :
    CodeStrict (marginals h m) (fun M => M.rank ≤ r ∧ IsReal M) ↔
      3*h + min h (aligned h r) ≤ m := by
  rw [code_marginals,joint_real hr,and_iff_left (by omega)]

theorem marginal_real_pure :
    CodeStrict (marginals h m) (fun M => M.rank ≤ 1 ∧ IsReal M) ↔ 3*h + h%2 ≤ m := by
  rw [marginal_real le_rfl,← order_real,order_one]

theorem marginal_complex (hr : 1 ≤ r) :
    CodeStrict (marginals h m) (fun M => M.rank ≤ r) ↔
      3*h + min h (1+Nat.log 2 r) ≤ m := by
  rw [code_marginals,joint_complex hr,and_iff_left (by omega)]

theorem marginal_pure (p : 1 ≤ h) :
    CodeStrict (marginals h m) (fun M => M.rank ≤ 1) ↔ 3*h+1 ≤ m := by
  rw [marginal_complex le_rfl,show 1+Nat.log 2 1 = 1 by decide,min_eq_right p]

theorem marginal_mixed : CodeStrict (marginals h m) (fun _ => True) ↔ 4*h ≤ m := by
  rw [code_marginals,joint_mixed,and_iff_left (by omega)]

assert_kernel_only marginal_ranks
assert_kernel_only marginal_real
assert_kernel_only marginal_real_pure
assert_kernel_only marginal_complex
assert_kernel_only marginal_pure
assert_kernel_only marginal_mixed
end
end TetraStereo.Clar.TorCost
