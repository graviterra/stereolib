import TetraStereo.Engine.RingRotorSplitDepthNewPremium

/-! # Expected length from the finite-horizon upper estimate -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ]

theorem Online.upper (H : Online μ ℱ X K v) (hv : Rule ℱ V) (hr : 0 < r)
    (hs : ∀ᵐ ω ∂μ, ∀ i < V ω, span X i ω < r) :
    Integrable (fun ω => (V ω : ℝ)) μ ∧
      2*v*(∫ ω, (V ω : ℝ) ∂μ) ≤ (r+K)^2 + K*(r+K) := by
  have ht (ω : Ω) : ∀ᶠ n in atTop, outlay V n ω = (V ω : ℝ) := by
    filter_upwards [eventually_ge_atTop (V ω)] with n hn
    rw [outlay,min_eq_left hn]
  have hm (ω : Ω) : Monotone fun n => outlay V n ω := by
    intro i j hij
    exact Nat.cast_le.mpr (min_le_min le_rfl hij)
  have hi : Integrable (fun ω => (V ω : ℝ)) μ := by
    have hh : Measurable (fun ω => (V ω : ℝ)) := measurable_from_nat.comp hv.meas
    refine ⟨hh.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal (Nat.cast_nonneg _)]
    have hz : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (outlay V n ω) ∂μ)
        atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (V ω : ℝ) ∂μ)) := by
      apply lintegral_tendsto_of_tendsto_of_monotone
      · exact fun i => (hv.outlay_meas i).ennreal_ofReal.aemeasurable
      · exact Eventually.of_forall fun ω i j hij => ENNReal.ofReal_le_ofReal (hm ω hij)
      · exact Eventually.of_forall fun ω => tendsto_const_nhds.congr'
          ((ht ω).mono fun n hn => (congrArg ENNReal.ofReal hn).symm)
    refine lt_of_le_of_lt (le_of_tendsto' hz ?_)
      (ENNReal.ofReal_lt_top (r := ((r+K)^2+K*(r+K))/(2*v)))
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hv.outlay_int n)
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by have := H.nondegenerate; positivity)).mpr
      (H.outlay_upper hv hr hs n))
  have hz := integral_tendsto_of_tendsto_of_monotone (fun n => hv.outlay_int n)
    hi (Eventually.of_forall hm) (Eventually.of_forall fun ω => tendsto_const_nhds.congr'
      ((ht ω).mono fun n hn => hn.symm))
  exact ⟨hi,le_of_tendsto' (hz.const_mul (2*v)) (H.outlay_upper hv hr hs)⟩

assert_kernel_only Online.upper
end TetraStereo.Engine.RingSaddle.Depth
