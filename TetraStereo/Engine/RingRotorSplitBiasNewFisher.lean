import TetraStereo.Engine.RingRotorSplitBiasNewMoments

/-! # Fisher information in the full curve augmented by the ultimate minimum time -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x y : ℝ}

theorem pair_score (hx : 0 < x) (hy : 0 < y) (p : PairObs) :
    deriv (fun u => log (pairWeight x u p)) y = 1/y - scoreView y p :=
  (pair_derivative hx hy p).deriv

theorem scoreView_meas (y : ℝ) : Measurable (scoreView y) :=
  pairOffset_meas.add (measurable_const.mul measurable_snd)

theorem Process.pair_centered (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    (∫ p, deriv (fun u => log (pairWeight x u p)) y ∂P.pairLaw y) = 0 := by
  simp_rw [pair_score hx hy]
  have hm : Measurable (fun p => 1/y - scoreView y p) :=
    measurable_const.sub (scoreView_meas y)
  rw [pairLaw,integral_map (P.pair_meas hy) hm.aestronglyMeasurable]
  change (∫ ω, 1/y - combined y ω ∂P.law y) = _
  obtain ⟨hi,he⟩ := P.combined_mean hy
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,he,sub_self]

theorem Process.pair_fisher (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    (∫ p, (deriv (fun u => log (pairWeight x u p)) y)^2 ∂P.pairLaw y) = 3/(2*y^2) := by
  simp_rw [pair_score hx hy]
  have hm : Measurable (fun p => (1/y - scoreView y p)^2) :=
    (measurable_const.sub (scoreView_meas y)).pow_const _
  rw [pairLaw,integral_map (P.pair_meas hy) hm.aestronglyMeasurable]
  change (∫ ω, (1/y - combined y ω)^2 ∂P.law y) = _
  obtain ⟨hi,he⟩ := P.combined_mean hy
  obtain ⟨hi',he'⟩ := P.combined_square hy
  have h (u : ℝ) : (1/y-u)^2 = (1/y)^2 - 2*(1/y)*u + u^2 := by ring
  simp_rw [h]
  have hi0 : Integrable (fun ω => (1/y)^2 - 2*(1/y)*combined y ω) (P.law y) :=
    (integrable_const _).sub (hi.const_mul _)
  rw [integral_add hi0 hi',
    integral_sub (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,he,he']
  field_simp
  ring

assert_kernel_only pair_score
assert_kernel_only Process.pair_centered
assert_kernel_only Process.pair_fisher
end TetraStereo.Engine.RingSaddle.Wiener
