import TetraStereo.Engine.RingRotorSplitConcave
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A sharp two-scale test for the logarithmic slope
The primal and polarized tests force differentiability at every positive t.
For a factor k the gain is trapped between the weighted harmonic and arithmetic
means of 1 and k, with weight equal to the actual logarithmic derivative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Real

namespace TetraStereo.Engine.RingSaddle.Bridge.Scale
variable {g : ℝ → ℝ} {a t u p k : ℝ}

def Shape (g : ℝ → ℝ) := ∀ t > 0, ∃ p, Witness g t p

/-- The slope with respect to log inverse variance. -/
def response (g : ℝ → ℝ) (t : ℝ) := (t * deriv g t) / g t

theorem finite_shape (a : ℝ) {xs : List (ℝ × ℝ)} (h : ∀ z ∈ xs, 0 ≤ z.2) :
    Shape (value a xs) := fun _ => witness a h

namespace Witness

theorem secants (h : Witness g t p) (ht : 0 < t) (hu : 0 < u) :
    p/u * (u-t) ≤ g u - g t ∧ g u - g t ≤ p/t * (u-t) := by
  constructor
  · rw [show p/u*(u-t) = p*(1-t/u) by field_simp]
    linarith only [h.lower u hu 1 1]
  · rw [show p/t*(u-t) = p*(u/t-1) by field_simp]
    linarith only [h.upper u hu]

theorem diff (h : Witness g t p) (ht : 0 < t) : HasDerivAt g (p/t) t := by
  have hlim : Tendsto (fun u => p/u) (𝓝 t) (𝓝 (p/t)) :=
    tendsto_const_nhds.div tendsto_id ht.ne'
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hlim.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT ht] with u hu
      rw [slope_def_field,le_div_iff_of_neg (sub_neg.mpr hu.2)]
      exact (h.secants ht hu.1).2
    · filter_upwards [Ioo_mem_nhdsLT ht] with u hu
      rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr hu.2)]
      exact (h.secants ht hu.1).1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hlim.mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change t < u at hu
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hu)]
      exact (h.secants ht (ht.trans hu)).1
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change t < u at hu
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hu)]
      exact (h.secants ht (ht.trans hu)).2

theorem response_eq (h : Witness g t p) (ht : 0 < t) : response g t = p/g t := by
  rw [response,(h.diff ht).deriv,mul_div_cancel₀ _ ht.ne']

theorem reciprocal (h : Witness g t p) (hg : 0 < g t) (ht : 0 < t) (hu : 0 < u) :
    g t ^ 2 ≤ (g t + p * (t/u-1)) * g u := by
  let b := g t + p * (t/u-1)
  have hb : 0 < b := by
    have hp := h.nonneg
    rcases hp.eq_or_lt with he|he
    · simp [b,← he,hg]
    · unfold b
      linarith only [h.le,mul_pos he (div_pos ht hu)]
  apply le_of_mul_le_mul_left _ hb
  have hl : 2 * g t * g t * b ≤ b * g t ^ 2 + g u * b ^ 2 := h.lower u hu (g t) b
  change b * g t ^ 2 ≤ b * (b * g u)
  linarith only [hl]

end Witness

namespace Shape

theorem concavity (h : Shape g) : ConcaveOn ℝ (Ioi 0) g := concave_of_witness h

theorem differentiated (h : Shape g) (ht : 0 < t) : DifferentiableAt ℝ g t := by
  obtain ⟨p,hp⟩ := h t ht
  exact (hp.diff ht).differentiableAt

theorem tangent (h : Shape g) (ht : 0 < t) : Witness g t (t * deriv g t) := by
  obtain ⟨p,hp⟩ := h t ht
  rw [(hp.diff ht).deriv,mul_div_cancel₀ _ ht.ne']
  exact hp

theorem bounds (h : Shape g) (ht : 0 < t) : response g t ∈ Icc 0 1 := by
  obtain ⟨p,hp⟩ := h t ht
  rw [hp.response_eq ht]
  have hg := hp.nonneg.trans hp.le
  refine ⟨div_nonneg hp.nonneg hg,?_⟩
  rcases hg.eq_or_lt with he|he
  · simp [← he]
  · exact (div_le_one he).mpr hp.le

theorem monotone (h : Shape g) (ht : 0 < t) (htu : t ≤ u) : g t ≤ g u := by
  obtain ⟨p,hp⟩ := h t ht
  have hu := ht.trans_le htu
  exact sub_nonneg.mp ((mul_nonneg (div_nonneg hp.nonneg hu.le)
    (sub_nonneg.mpr htu)).trans (hp.secants ht hu).1)

theorem sharp (h : Shape g) (ht : 0 < t) (hg : 0 < g t) (hk : 0 < k) :
    1 / (1 + response g t * (1/k - 1)) ≤ g (k*t) / g t ∧
    g (k*t) / g t ≤ 1 + response g t * (k - 1) := by
  obtain ⟨p,hp⟩ := h t ht
  have hu := mul_pos hk ht
  have hb := hp.reciprocal hg ht hu
  have ha := hp.upper _ hu
  rw [show t / (k*t) = 1/k by field_simp] at hb
  rw [mul_div_cancel_right₀ _ ht.ne'] at ha
  have hv := h.bounds ht
  have hd : 0 < 1 + response g t * (1/k - 1) := by
    rcases hv.1.eq_or_lt with he|he
    · simp [← he]
    · linarith only [hv.2,mul_pos he (one_div_pos.mpr hk)]
  constructor
  · rw [div_le_div_iff₀ hd hg, hp.response_eq ht]
    apply le_of_mul_le_mul_left _ hg
    field_simp at hb ⊢
    linarith only [hb]
  · rw [hp.response_eq ht,div_le_iff₀ hg]
    field_simp
    linarith only [ha]

/-- Directly in the manuscript's log-standard-deviation parameterization. -/
theorem log_deriv (h : Shape g) (s : ℝ) (hg : 0 < g (exp (2*s))) :
    HasDerivAt (fun x => log (g (exp (2*x))) / 2) (response g (exp (2*s))) s := by
  have hx := (((hasDerivAt_id' s).const_mul (2:ℝ)).exp)
  have hd := (((h.differentiated (exp_pos (2*s))).hasDerivAt.comp s hx).log hg.ne').div_const 2
  convert hd using 1
  simp only [response,Function.comp_apply]
  ring

end Shape

assert_kernel_only Shape.differentiated
assert_kernel_only Shape.sharp
assert_kernel_only Shape.log_deriv
end TetraStereo.Engine.RingSaddle.Bridge.Scale
end
