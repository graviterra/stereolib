import TetraStereo.Combinatorics.FourLawRUPowers

/-! The rank-three block yields an outer product of centered first moments. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {A B : Finset F}

def V (A : Finset F) (i : ℕ) : F := U A 0 0 * U A i 1 - U A i 0 * U A 0 1

theorem first_entry (A : Finset F) (i j : ℕ) :
    entry A 1 i j = U A i 2 * U A j 0 + U A i 0 * U A j 2 - 2 * U A i 1 * U A j 1 := by
  rw [expansion]
  norm_num [coef,sum_range_succ,Nat.choose]
  ring

theorem outer (A : Finset F) (i j : ℕ) :
    2 * (V A i * V A j) =
      U A 0 0 * U A j 0 * entry A 1 i 0 + U A 0 0 * U A i 0 * entry A 1 0 j -
      U A 0 0 ^ 2 * entry A 1 i j - U A i 0 * U A j 0 * entry A 1 0 0 := by
  simp only [V,first_entry]
  ring

theorem orientation {k : ℕ} (two : (2:F) ≠ 0)
    (even : ∀ i ≤ k, U A i 0 = U B i 0)
    (e : ∀ i ≤ k, ∀ j ≤ k, entry A 1 i j = entry B 1 i j) :
    ∃ t : F, t^2 = 1 ∧ ∀ i ≤ k, V A i = t * V B i := by
  have prod (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ k) :
      V A i * V A j = V B i * V B j := by
    have z := Nat.zero_le k
    apply mul_left_cancel₀ two
    rw [outer,outer,even 0 z,even i hi,even j hj,e i hi 0 z,e 0 z j hj,e i hi j hj,e 0 z 0 z]
  by_cases n : ∃ j ≤ k, V B j ≠ 0
  · obtain ⟨j,hj,nz⟩ := n
    have h := prod j hj j hj
    rw [← sq,← sq,sq_eq_sq_iff_eq_or_eq_neg] at h
    rcases h with h|h
    · refine ⟨1,one_pow _,fun i hi => ?_⟩
      have d := prod i hi j hj
      rw [h] at d
      rw [one_mul,mul_right_cancel₀ nz d]
    refine ⟨-1,by ring,fun i hi => ?_⟩
    have d := prod i hi j hj
    rw [h,mul_neg,← neg_mul] at d
    rw [← mul_right_cancel₀ nz d]
    ring
  push Not at n
  refine ⟨1,one_pow _,fun i hi => ?_⟩
  have d := prod i hi i hi
  rw [n i hi,mul_zero] at d
  rw [n i hi,mul_zero]
  exact (mul_eq_zero.mp d).elim id id

assert_kernel_only outer
assert_kernel_only orientation
end
end TetraStereo.Four.Completion
