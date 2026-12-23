import TetraStereo.Engine.RingRotorSplitArcMesh

/-! # A length estimate for the expected variation of a squared residual -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.Uniform

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
  {l r B : ℝ}

structure Band (μ : Measure Ω) (X : ℝ → Ω → ℝ) (l r B : ℝ) : Prop where
  pos : 0 < B
  paid : ∀ s ∈ Icc l r, Integrable (fun w => X s w ^ 2) μ
  small : ∀ s ∈ Icc l r, (∫ w, X s w ^ 2 ∂μ) ≤ B
  paid_diff : ∀ s t, Integrable (fun w => (X t w-X s w)^2) μ
  diff : ∀ s t, s < t → (∫ w, (X t w-X s w)^2 ∂μ) ≤ 4*(t-s)^2
  paths : ∀ w, Continuous (fun t => X t w)

private theorem elementary (s t a d : ℝ) :
    2*d*a*|t^2-s^2| ≤ a^2*(t-s)^2 + 2*d^2*(t^2+s^2) := by
  have h := sq_nonneg (d*(t-s))
  cases le_total (0:ℝ) (t^2-s^2) with
  | inl h₀ =>
    rw [abs_of_nonneg h₀]
    linarith only [h,sq_nonneg (a*(t-s)-d*(t+s))]
  | inr h₀ =>
    rw [abs_of_nonpos h₀]
    linarith only [h,sq_nonneg (a*(t-s)+d*(t+s))]

theorem Band.budget (h : Band μ X l r B) {s t : ℝ}
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hst : s < t) :
    (∫ ω, |X t ω ^ 2 - X s ω ^ 2| ∂μ) ≤ 4*√B*(t-s) := by
  have hi := ((h.paid _ ht).sub (h.paid _ hs)).abs
  have hm := (h.paid _ ht).add (h.paid _ hs)
  have hd := h.paid_diff s t
  have he := integral_mono (hi.const_mul (2*(t-s)*√B))
    ((hd.const_mul (√B^2)).add (hm.const_mul (2*(t-s)^2))) (fun w =>
      elementary (X s w) (X t w) (√B) (t-s))
  erw [integral_const_mul, integral_add (hd.const_mul _) (hm.const_mul _),
    integral_const_mul,integral_const_mul, integral_add (h.paid _ ht) (h.paid _ hs),
    sq_sqrt h.pos.le] at he
  have hd' := sub_pos.mpr hst
  have hp := h.pos
  apply le_of_mul_le_mul_left _ (show 0 < 2*(t-s)*√B by positivity)
  apply he.trans
  rw [show 2*(t-s)*√B*(4*√B*(t-s)) = B*(4*(t-s)^2)+2*(t-s)^2*(B+B) by
    linear_combination 8*(t-s)^2 * sq_sqrt h.pos.le]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.diff s t hst) h.pos.le)
    (mul_le_mul_of_nonneg_left (add_le_add (h.small _ ht) (h.small _ hs)) (by positivity))

assert_kernel_only Band.budget
end TetraStereo.Engine.RingSaddle.Spectral.Uniform
