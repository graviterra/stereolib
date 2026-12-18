import TetraStereo.Combinatorics.UniversalMolClarSixEightSpare

/-! # A robust eleven-point separator in degree seven and its doubling tower
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


theorem seven : ∃ S, Robust 7 S := by
  obtain ⟨z,r,a,b⟩ := perturbation
  have e : z ∉ core := r.1.1.1
  refine complete (S := insert z core) ?_ ?_ r.1.2 ?_
  · rw [card_insert_of_notMem e,core_count]
  · intro v h
    rcases mem_insert.mp h with rfl|h
    · exact a
    exact core_above _ h
  intro v h
  rcases mem_insert.mp h with rfl|h
  · rw [erase_insert e]
    exact core_six
  rw [erase_insert_of_ne (show z ≠ v from fun u => e (u.symm ▸ h))]
  rcases mem_union.mp h with u|u
  · exact r.2 ⟨v,u⟩
  obtain ⟨w,m,rfl⟩ := mem_image.mp u
  exact spare r a b m

theorem tower_from {m : ℕ} (j : 2 ≤ m) (h : ∃ S, Robust m S) (l : ℕ) :
    ∃ S, Robust (m*2^l) S := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    obtain ⟨S,u⟩ := ih
    rw [pow_succ,←mul_assoc,mul_comm _ 2]
    exact doubles u (j.trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem tower (l : ℕ) : ∃ S, Robust (7*2^l) S := tower_from (by decide) seven l

assert_kernel_only seven
assert_kernel_only tower
end
end TetraStereo.Clar.Six.Eight
