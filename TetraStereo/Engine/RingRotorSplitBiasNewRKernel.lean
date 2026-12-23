import TetraStereo.Engine.RingRotorSplitBiasNewRSup
import TetraStereo.Engine.RingRotorSplitLadderSecant

/-! # Clock-free increment bounds for each score and its two rotating weights -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

theorem mix_gap {d : ℝ} (hd : 0 ≤ d) (h : ℝ) : 2 - 2*mix d h ≤ d^2/2 := by
  have he : exp (-d) = exp (-h)*exp (-(d-h)) := by rw [← exp_add]; congr 1; ring
  have hp : 0 < 1 + exp (-d) := by positivity
  have hf : (1-exp (-h))*(1-exp (-(d-h))) ≤ d^2/4 := by
    rcases le_total h 0 with ha|ha
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.one_le_exp (by linarith)))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))).trans (by positivity)
    rcases le_total d h with hb|hb
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        (sub_nonpos.mpr (Real.one_le_exp (by linarith)))).trans (by positivity)
    have hu := mul_le_mul
      (show 1-exp (-h) ≤ h by linarith [add_one_le_exp (-h)])
      (show 1-exp (-(d-h)) ≤ d-h by linarith [add_one_le_exp (-(d-h))])
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) ha
    nlinarith only [hu,sq_nonneg (d-2*h)]
  unfold mix
  field_simp
  linarith only [he,hf,mul_nonneg (sq_nonneg d) (exp_pos (-d)).le]

theorem vector_gap (h : s < t) (c : ℝ) :
    (leftWeight (t-c)-leftWeight (s-c))^2 +
    (rightWeight (t-c)-rightWeight (s-c))^2 ≤ (t-s)^2/2 := by
  have he := mix_gap (show 0 ≤ (t-c)-(s-c) by linarith) (soft (t-c)-soft (s-c))
  rw [mix_soft,kernel_dot,show t-c-(s-c) = t-s by ring] at he
  linarith only [he,weight_unit (s-c),weight_unit (t-c)]

theorem pair_moments (s t a b : ℝ) :
    MemLp (fun ω => a*E.Z s ω + b*E.Z t ω) 2 μ ∧
    (∫ ω, (a*E.Z s ω + b*E.Z t ω)^2 ∂μ) = a^2+b^2+2*a*b*E.covariance s t := by
  have hv : 0 ≤ a^2+b^2+2*a*b*E.covariance s t := by
    by_cases h : 0 ≤ a*b
    · linarith only [sq_nonneg (a-b),mul_le_mul_of_nonneg_left (E.covariance_abs s t).1 h]
    linarith only [sq_nonneg (a+b),mul_le_mul_of_nonpos_left (E.covariance_abs s t).2 (le_of_not_ge h)]
  have hm := Wiener.moments (((E.measurable_Z s).const_mul a).add
    ((E.measurable_Z t).const_mul b)) hv (E.pair s t a b)
  exact ⟨hm.1,hm.2.2⟩

theorem unit_moments (s : ℝ) :
    MemLp (E.Z s) 2 μ ∧ (∫ ω, E.Z s ω^2 ∂μ) = 1 := by
  simpa using E.pair_moments s s 1 0

assert_kernel_only mix_gap
assert_kernel_only vector_gap
assert_kernel_only pair_moments
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
