import TetraStereo.Combinatorics.FourEleven

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Eleven
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A single explicit count distinguishes the pair. -/
theorem witness : countBits [0,1,2,3,5,6] x = 52 ∧
    countBits [0,1,2,3,5,6] y = 68 := by decide +kernel

theorem apart : parityCounts 6 x ≠ parityCounts 6 y := by
  intro eq
  have h : negative [0,1,2,3,5,6] x = negative [0,1,2,3,5,6] y :=
    congrFun eq ⟨[1,2,3,5,6],rfl⟩
  rw [← countBits_spec,← countBits_spec,witness.1,witness.2] at h
  contradiction

theorem distinct : x ∉ views y :=
  fun a => apart ((one_arity (by decide) (by decide)).mpr (view_eq a _))

theorem equal_five : record 5 x = record 5 y :=
  complete_record.mpr ((parity (by decide)).mpr
    ((one_arity (by decide) (by decide)).mp (fourBits_iff.mp equal_four)))

/-- Six is the exact worst-case invariant measurement order at length eleven. -/
theorem exact_six : (record 5 x = record 5 y ∧ x ∉ views y) ∧
    (∀ u v : ZMod 11 → Bool, parityCounts 6 u = parityCounts 6 v ↔ u ∈ views v) := by
  refine ⟨⟨equal_five,distinct⟩,fun u v => minority (by decide) (by decide) ?_⟩
  have h := wt_flip u
  rw [wt_card,wt_card] at h
  have k : (ones (flip u)).card + (ones u).card = 11 := by
    exact_mod_cast (eq_sub_iff_add_eq.mp h)
  omega

assert_kernel_only exact_six
assert_kernel_only witness
end Eleven

end
end TetraStereo.Four
