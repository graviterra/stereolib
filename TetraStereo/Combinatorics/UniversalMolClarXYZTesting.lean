import TetraStereo.Combinatorics.UniversalMolClarXYZPolar
import TetraStereo.Combinatorics.UniversalMolClarSamplingDecision

/-! # Exact discrimination of the two conjugate relative phases -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Sampling
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

theorem erasure (c : Chart E) (P Q : Drawing E) :
    erases (law c P Q true) (law c P Q false) := by
  intro z
  rw [intensity,intensity]
  by_cases h : (interference c P Q z).im = 0
  · simp [h]
  have n : interference c P Q z ≠ 0 := fun r => h (by rw [r];rfl)
  have q := quad c P Q z
  rw [(disjoint c P Q z).resolve_right h,abs_zero,zero_add,common n] at q
  rw [common n]
  simp only [ite_true,Bool.false_eq_true,ite_false]
  rcases le_total 0 (interference c P Q z).im with k|k
  · rw [abs_of_nonneg k] at q
    exact .inr (.inl (by nlinarith))
  rw [abs_of_nonpos k] at q
  exact .inr (.inr (by nlinarith))

theorem indistinct (c : Chart E) (e : P ≠ Q) :
    shared (law c P Q true) (law c P Q false) = 1 - affinity c P Q / 2 := by
  rw [shared_l1 (proper c P Q true) (proper c P Q false)]
  have w (z : Bits I) : |law c P Q true z - law c P Q false z| =
      2 * |(interference c P Q z).im| := by
    rw [intensity,intensity]
    simp only [ite_true,Bool.false_eq_true,ite_false,add_sub_add_left_eq_sub]
    rw [show ∀ x : ℝ, -x - x = -(2*x) by intro x;ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [w,←mul_sum,(halves c e).2]
  ring

theorem affinity_closed (c : Chart E) (P Q : Drawing E) :
    affinity c P Q = 1 / 2 ^ (distance c P Q / 2) := by
  have k := reciprocal c P Q
  rw [even_distance,pow_mul',Real.sqrt_sq (by positivity)] at k
  rw [even_distance,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact (eq_div_iff (by positivity)).mpr ((mul_comm ..).trans k)

theorem exact_error (c : Chart E) (e : P ≠ Q) (n : ℕ) :
    optimum (iid (law c P Q true) n) (iid (law c P Q false) n)
      ((1 - 1 / 2 ^ (distance c P Q / 2 + 1)) ^ n / 2) := by
  have h := optimal_transcript (proper c P Q true) (proper c P Q false) (erasure c P Q) n
  rwa [indistinct c e,affinity_closed,div_div,←pow_succ] at h

assert_kernel_only erasure
assert_kernel_only affinity_closed
assert_kernel_only exact_error
end
end TetraStereo.Clar.XYZ
