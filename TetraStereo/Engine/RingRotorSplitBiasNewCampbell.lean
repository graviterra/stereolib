import TetraStereo.Engine.RingRotorSplitBiasNewIntensityMeasure

/-! # Campbell formula on the actual full set of positive-drift turns -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

theorem Process.turnMeasure_eq (P : Process μ ℱ B) (hx : 0 < x) :
    (P.turnMeasure x).restrict (Ioi 0) = (intensityMeasure x).restrict (Ioi 0) := by
  have hall : Ioi (0:ℝ) = ⋃ n : ℕ, Ici (1/((n:ℝ)+1)) := by
    ext u
    simp only [mem_Ioi,mem_iUnion,mem_Ici]
    constructor
    · intro hu
      obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds hu)).exists
      exact ⟨n,hn.le⟩
    rintro ⟨n,hn⟩
    exact lt_of_lt_of_le (by positivity) hn
  rw [hall,Measure.restrict_iUnion_congr]
  intro n
  apply Measure.ext_of_Ico'
  · intro a b _
    rw [Measure.restrict_apply measurableSet_Ico,Ico_inter_Ici]
    have hp : 0 < a ⊔ (1/((n:ℝ)+1)) := lt_of_lt_of_le (by positivity) le_sup_right
    rcases lt_or_ge (a ⊔ (1/((n:ℝ)+1))) b with hh|hh
    · rw [P.turnMeasure_interval hx hp hh]
      exact ENNReal.ofReal_ne_top
    rw [Ico_eq_empty_of_le hh]; simp
  intro a b _
  rw [Measure.restrict_apply measurableSet_Ico,Measure.restrict_apply measurableSet_Ico,
    Ico_inter_Ici]
  have hp : 0 < a ⊔ (1/((n:ℝ)+1)) := lt_of_lt_of_le (by positivity) le_sup_right
  rcases lt_or_ge (a ⊔ (1/((n:ℝ)+1))) b with hh|hh
  · rw [P.turnMeasure_interval hx hp hh,intensityMeasure_interval hx hp hh]
  rw [Ico_eq_empty_of_le hh]; simp

theorem turnIntensity_meas (x : ℝ) : Measurable (turnIntensity x) :=
  measurable_id.mul (measurable_const.mul (measurable_const.div
    ((continuous_sinh.comp (continuous_const.mul continuous_id)).measurable.pow_const 2)))

theorem Process.campbell (P : Process μ ℱ B) (hx : 0 < x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∑' r : switches ω, f r ∂P.law x) =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (x^2 * r / sinh (x*r)^2) * f r := by
  have he := P.turnMeasure_sum hx (hf.indicator (measurableSet_Ioi (a := 0)))
  rw [lintegral_indicator measurableSet_Ioi,P.turnMeasure_eq hx,intensityMeasure,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (turnIntensity_meas x).ennreal_ofReal hf
      measurableSet_Ioi] at he
  simp only [Pi.mul_apply,turnIntensity_eq] at he
  rw [he]
  apply lintegral_congr
  intro ω
  apply tsum_congr
  intro r
  exact (indicator_of_mem (show (r:ℝ) ∈ Ioi 0 from r.property.1) f).symm

assert_kernel_only Process.turnMeasure_eq
assert_kernel_only Process.campbell
end TetraStereo.Engine.RingSaddle.Wiener
