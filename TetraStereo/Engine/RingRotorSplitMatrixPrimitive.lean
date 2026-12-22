import TetraStereo.Engine.RingRotorSplitMatrixTent
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The compensated primitive has a compactly supported Taylor envelope -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust


namespace Tent

lemma support {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, M ≤ |x| → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -M) (b := M)) fun x hx => h x ?_
  exact le_of_not_gt fun he => hx ⟨(abs_lt.mp he).1.le,(abs_lt.mp he).2.le⟩

lemma deriv (t x : ℝ) : HasDerivAt (primitive t) (diff t x) x := by
  have h := diff_continuous t
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma cont (t : ℝ) : Continuous (primitive t) :=
  continuous_iff_continuousAt.mpr fun x => (deriv t x).continuousAt

lemma slope (t z u : ℝ) :
    ∃ x, |x-z| ≤ |u| ∧ primitive t (z+u) - primitive t z = u*diff t x := by
  have hm (a b : ℝ) (h : a < b) := exists_hasDerivAt_eq_slope (primitive t) (diff t) h
    (cont t).continuousOn (fun x _ => deriv t x)
  rcases lt_trichotomy 0 u with h|rfl|h
  · obtain ⟨x,⟨hx,hy⟩,he⟩ := hm z (z+u) (by linarith)
    rw [add_sub_cancel_left,eq_div_iff h.ne'] at he
    exact ⟨x,by rw [abs_of_pos (sub_pos.mpr hx),abs_of_pos h]; linarith,by linarith⟩
  · exact ⟨z,by simp⟩
  · obtain ⟨x,⟨hx,hy⟩,he⟩ := hm (z+u) z (by linarith)
    rw [eq_div_iff (by linarith)] at he
    exact ⟨x,by rw [abs_of_neg (sub_neg.mpr hy),abs_of_neg h]; linarith,by linarith⟩

lemma local_error (t z u : ℝ) :
    |primitive t (z+u) - primitive t z - u*diff t z| ≤ u^2 * (2+t^2) := by
  obtain ⟨x,hx,he⟩ := slope t z u
  rw [he,← mul_sub,abs_mul]
  have h := (diff_lip t x z).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [mul_left_comm,← sq,sq_abs]
  nlinarith [sq_nonneg u]

variable {t : ℝ} (ht : 1 ≤ |t|)
include ht

theorem primitive_off {x : ℝ} (hx : 3 ≤ |x|) : primitive t x = 0 := by
  rcases le_or_gt x (-3) with h|h
  · have he : EqOn (diff t) (fun _ => 0) (uIcc (-3) x) := by
      rw [uIcc_of_ge h]
      exact fun y hy => diff_off ht (by linarith [hy.2,neg_le_abs y])
    rw [primitive,intervalIntegral.integral_congr he]
    simp
  have hp : 3 ≤ x := le_of_not_gt fun hh => not_lt_of_ge hx (abs_lt.mpr ⟨h,hh⟩)
  rw [primitive,intervalIntegral.integral_of_le h.le,← cancellation ht]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  exact diff_off ht (le_of_not_gt fun he => hy ⟨(abs_lt.mp he).1,(abs_lt.mp he).2.le.trans hp⟩)

theorem probe : Probe (primitive t) (diff t) (envelope t) := by
  have he {x : ℝ} (hx : |x| ≤ 4) : 2+t^2 ≤ envelope t x := by
    apply le_mul_of_one_le_right (by positivity : 0 ≤ 2+t^2)
    exact le_max_of_le_left (by linarith)
  refine ⟨cont t,diff_continuous t,by unfold envelope; fun_prop,
    support (M := 3) (fun _ => primitive_off ht),support (M := 3) (fun _ => diff_off ht),
    support (M := 5) ?_,?_,?_⟩
  · intro x hx
    rw [envelope,max_eq_right (by linarith),mul_zero]
  · intro x
    rcases le_or_gt |x| 4 with hx|hx
    · exact (diff_bound t x).trans (he hx)
    rw [diff_off ht (show 3 ≤ |x| by linarith),abs_zero]
    exact mul_nonneg (by positivity) (le_max_right _ _)
  · intro z u hu
    rcases le_or_gt |z| 4 with h|h
    · exact (local_error t z u).trans (mul_le_mul_of_nonneg_left (he h) (sq_nonneg _))
    have hz : 3 ≤ |z| := by linarith
    have hy : 3 ≤ |z+u| := by linarith [abs_sub_abs_le_abs_add z u]
    simp only [primitive_off ht hy,primitive_off ht hz,diff_off ht hz,mul_zero,sub_zero,abs_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (le_max_right _ _))

assert_kernel_only probe
end Tent
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
