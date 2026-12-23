import TetraStereo.Engine.RingRotorSplitCaptureCost

/-! # Simultaneous capture by anchor signs with probability tending to one -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open Mesh
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  (E : ScoreCurve μ) {s t : ℝ} {l r : ι → ℝ}

theorem capture {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    (C : ∀ n, ScoreCurve (P n)) (s t : ℕ → ℝ) (l r : ℕ → ι → ℝ)
    (hp : ∀ᶠ n in atTop, s n < t n ∧ Probes (s n) (t n) (l n) (r n))
    (ha : Tendsto (fun n => ∫ x in s n..t n, (C n).pace x) atTop
      (𝓝 ((Fintype.card ι:ℝ)/2)))
    (hc : ∀ i, Tendsto (fun n => (C n).covariance (l n i) (r n i)) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).real {ω | ¬ (C n).covered (s n) (t n) (l n) (r n) ω})
      atTop (𝓝 0) := by
  have h (i : ι) :
      Tendsto (fun n => arccos ((C n).covariance (l n i) (r n i)) / π) atTop (𝓝 (1/2)) := by
    have ht := ((continuous_arccos.tendsto 0).comp (hc i)).div_const π
    rwa [arccos_zero,show π/2/π = 1/2 by field_simp] at ht
  have ht := ha.sub (tendsto_finset_sum Finset.univ fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_one_div,sub_self] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (hp.mono fun n hn => (C n).deficit hn.1 hn.2)

assert_kernel_only capture
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
