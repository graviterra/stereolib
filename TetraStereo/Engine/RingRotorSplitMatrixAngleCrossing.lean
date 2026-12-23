import TetraStereo.Engine.RingRotorSplitMatrixAngleCovariance

/-! # Complementary response levels force a crossing even with an infinite horizon -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (energy Admissible energy_analytic)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (E : ScoreCurve μ)
  {s t d : ℝ}

def Passage (s t d : ℝ) :=
  (Profile.slope E.K s = d ∧ Profile.slope E.K t = 1-d) ∨
  (Profile.slope E.K s = 1-d ∧ Profile.slope E.K t = d)

theorem passage_lower (h : s ≤ t) (hd : 0 ≤ d) (hd' : d ≤ 1) (hp : E.Passage s t d) :
    1/2 - 2*arcsin (√d)/π ≤ arccos (E.covariance s t)/π := by
  have he : 1/2 - 2*arcsin (√d)/π = (π/2 - 2*arcsin (√d))/π := by field_simp
  rw [he]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  by_cases hθ : 0 ≤ π/2 - 2*arcsin (√d)
  · have hθ' : π/2 - 2*arcsin (√d) ≤ π := by
      linarith only [pi_pos,arcsin_nonneg.mpr (sqrt_nonneg d)]
    apply le_trans (arccos_cos hθ hθ').symm.le
    apply antitone_arccos
    rw [cos_pi_div_two_sub,sin_two_mul,sin_arcsin
      (by linarith only [sqrt_nonneg d] : -1 ≤ √d) (sqrt_le_one.mpr hd'),cos_arcsin,sq_sqrt hd]
    apply (E.covariance_upper h).trans
    rcases hp with ⟨hs,ht⟩|⟨hs,ht⟩ <;> rw [ht,hs,sub_sub_cancel] <;> exact le_of_eq (by ring)
  exact (le_of_not_ge hθ).trans (arccos_nonneg _)

variable [IsProbabilityMeasure μ]

theorem forced (h : s < t) (hd : 0 ≤ d) (hd' : d ≤ 1) (hp : E.Passage s t d) :
    1/2 - 2*arcsin (√d)/π ≤ μ.real {w | E.Z s w * E.Z t w < 0} ∧
    μ.real {w | E.Z s w * E.Z t w < 0} ≤ μ.real {w | ∃ x ∈ Ioo s t, E.Z x w = 0} ∧
    μ.real {w | E.Z s w * E.Z t w < 0} ≤ (∫ x in s..t, E.pace x) := by
  refine ⟨by rw [E.velocity_opposite]; exact E.passage_lower h.le hd hd' hp,?_,?_⟩
  · refine measureReal_mono ?_
    intro w hw
    have hc := (E.Z_continuous w).continuousOn (s := Icc s t)
    change E.Z s w * E.Z t w < 0 at hw
    rcases mul_neg_iff.mp hw with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact intermediate_value_Ioo' h.le hc ⟨h₂,h₁⟩
    exact intermediate_value_Ioo h.le hc ⟨h₁,h₂⟩
  rw [E.velocity_opposite]
  exact sub_nonneg.mp (measureReal_nonneg.trans (E.misses_le h))

assert_kernel_only passage_lower
assert_kernel_only forced
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
