import TetraStereo.Engine.RingRotorSplitBiasNewSeries
import TetraStereo.Engine.RingRotorSplitWienerProductUniqueness

/-! # Identification in distribution by integer Laplace parameters -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
namespace ExponentialStream
variable {ι : Type*} [Countable ι] {a : ι → ℝ}

theorem arrival_meas (ha : ∀ i, 0 ≤ a i) (h : Summable a) :
    AEMeasurable (arrival a) (law ι) := by
  apply aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset ι))
    (f := fun U (z : ι → ℝ) => ∑ i ∈ U, a i*z i)
  · exact fun U => (show Measurable (fun z : ι → ℝ => ∑ i ∈ U, a i*z i) by fun_prop).aemeasurable
  · filter_upwards [stream_sum ha h] with z hz
    exact hz.hasSum

theorem arrival_pos (ha : ∀ i, 0 ≤ a i) : ∀ᵐ z ∂law ι, 0 ≤ arrival a z := by
  filter_upwards [ae_all_iff.mpr (fun i : ι => coord_positive i)] with z hz
  exact tsum_nonneg fun i => mul_nonneg (ha i) (hz i)

theorem identify {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (ha : ∀ i, 0 ≤ a i) (h : Summable a) (hp : ∀ᵐ t ∂ν, 0 ≤ t)
    (hl : ∀ n : ℕ, 0 < n → (∫ z, exp (-((n:ℝ)*z)) ∂ν) = lap a n) :
    ν = (law ι).map (arrival a) := by
  let Y := fun z : ℝ => exp (-z)
  have hy : Measurable Y := by unfold Y; fun_prop
  have hi : Function.Injective Y :=
    fun u v h => neg_injective (exp_injective h)
  apply (hy.measurableEmbedding hi).map_injective
  have hz := arrival_meas ha h
  have hp' : ∀ᵐ z ∂(law ι).map (arrival a), 0 ≤ z :=
    (ae_map_iff hz measurableSet_Ici).mpr (arrival_pos ha)
  letI := Measure.isProbabilityMeasure_map hz
  have hb {ρ : Measure ℝ} (hr : ∀ᵐ z ∂ρ, 0 ≤ z) : ∀ᵐ z ∂ρ, Y z ∈ Icc (0:ℝ) 1 :=
    hr.mono fun _ hw => ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hw)⟩
  apply compact_power_eq hy.aemeasurable hy.aemeasurable (hb hp) (hb hp')
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn' := Nat.pos_of_ne_zero hn
  have he (z) : Y z ^ n = exp (-((n:ℝ)*z)) := by
    rw [← mul_neg,exp_nat_mul]
  simp_rw [he]
  rw [hl n hn',integral_map hz (by fun_prop)]
  exact (arrival_laplace ha h (Nat.cast_pos.mpr hn')).symm

assert_kernel_only identify
end ExponentialStream
end TetraStereo.Engine.RingSaddle.Wiener
