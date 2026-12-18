import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanPower
import TetraStereo.Combinatorics.UniversalMolClarParityMesh

/-! # A sign-sensitive label chosen by the largest absolute component
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {u v : Space I}

def strongest (u : Space I) : I :=
  Classical.choose (univ.exists_max_image (fun i => |u i|) univ_nonempty)

def ink (u : Space I) := (strongest u, decide (0 < u (strongest u)))

theorem attains (u : Space I) : |u (strongest u)| = ‖u‖ := by
  apply le_antisymm
  · simpa using norm_le_pi_norm u (strongest u)
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact (Classical.choose_spec
    (univ.exists_max_image (fun j => |u j|) univ_nonempty)).2 i (mem_univ _)

theorem ink_neg (h : u ≠ 0) : ink (-u) = ((ink u).1,!(ink u).2) := by
  have e : strongest (-u) = strongest u := by simp [strongest]
  have m := norm_pos_iff.mpr h
  rw [←attains] at m
  rcases lt_or_gt_of_ne (abs_pos.mp m) with a|a
  · simp [ink,e,a,a.not_gt]
  simp [ink,e,a,a.not_gt]

theorem ink_near (h : dist u v < ‖u‖) (t : (ink u).1 = (ink v).1) :
    (ink u).2 = (ink v).2 := by
  change strongest u = strongest v at t
  have m := (norm_le_pi_norm (u-v) (strongest u)).trans_lt (show ‖u-v‖ < ‖u‖ by
    rwa [dist_eq_norm] at h)
  rw [Pi.sub_apply,Real.norm_eq_abs,←attains,abs_lt] at m
  rw [Bool.eq_iff_iff]
  simp only [ink,←t,decide_eq_true_eq]
  rcases le_total 0 (u (strongest u)) with a|a
  · rw [abs_of_nonneg a] at m
    constructor <;> intro <;> linarith
  rw [abs_of_nonpos a] at m
  constructor <;> intro <;> linarith

assert_kernel_only ink_neg
assert_kernel_only ink_near
end
end TetraStereo.Clar.Six.Fan
