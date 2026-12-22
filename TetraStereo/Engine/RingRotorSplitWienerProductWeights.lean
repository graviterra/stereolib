import TetraStereo.Engine.RingRotorSplitWienerProductUniqueness

/-!
# Removing an exponential test by finite-measure uniqueness
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

theorem weighted_power {X W : Ω → ℝ} (hi : Integrable W μ) (hp : 0 ≤ᵐ[μ] W) (n : ℕ) :
    (∫ ω, exp (-(X ω)) ^ n ∂(μ.withDensity (fun ω => ENNReal.ofReal (W ω)))) =
      ∫ ω, W ω * exp (-((n:ℝ)*X ω)) ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with ω hw
  simp only [ENNReal.toReal_ofReal hw,smul_eq_mul,← exp_nat_mul,mul_neg]

theorem weighted_laplace {X F H : Ω → ℝ} (hm : AEMeasurable X μ) (hh : 0 ≤ᵐ[μ] X)
    (hf : Integrable F μ) (hg : Integrable H μ) (hp : 0 ≤ᵐ[μ] F) (hr : 0 ≤ᵐ[μ] H)
    (eq : ∀ s : ℝ, 0 ≤ s →
      (∫ ω, F ω * exp (-(s*X ω)) ∂μ) = ∫ ω, H ω * exp (-(s*X ω)) ∂μ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ ω in X ⁻¹' S, F ω ∂μ) = ∫ ω in X ⁻¹' S, H ω ∂μ := by
  let Y := fun ω => exp (-(X ω))
  let ν := μ.withDensity (fun ω => ENNReal.ofReal (F ω))
  let ρ := μ.withDensity (fun ω => ENNReal.ofReal (H ω))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity hf.lintegral_lt_top.ne
  haveI : IsFiniteMeasure ρ := isFiniteMeasure_withDensity hg.lintegral_lt_top.ne
  have hν : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hρ : ρ ≪ μ := withDensity_absolutelyContinuous _ _
  have hy : AEMeasurable Y μ := hm.neg.exp
  have hb : ∀ᵐ ω ∂μ, Y ω ∈ Icc (0:ℝ) 1 :=
    hh.mono fun ω hw => ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hw)⟩
  have he : ν.map Y = ρ.map Y := by
    refine compact_power_eq (hy.mono_ac hν) (hy.mono_ac hρ) (hν.ae_le hb) (hρ.ae_le hb) ?_
    intro n
    exact (weighted_power (X := X) hf hp n).trans ((eq n (Nat.cast_nonneg n)).trans
      (weighted_power (X := X) hg hr n).symm)
  have hz := hS.preimage (show Measurable (fun x : ℝ => -log x) by fun_prop)
  have hev : ν (X ⁻¹' S) = ρ (X ⁻¹' S) := by
    have hx := congrArg (fun (ν' : Measure ℝ) => ν' ((fun x : ℝ => -log x) ⁻¹' S)) he
    dsimp only at hx
    rw [Measure.map_apply_of_aemeasurable (hy.mono_ac hν) hz,
      Measure.map_apply_of_aemeasurable (hy.mono_ac hρ) hz] at hx
    simpa only [← preimage_comp,Function.comp_def,Y,log_exp,neg_neg] using hx
  have hn := hm.nullMeasurableSet_preimage hS
  unfold ν ρ at hev
  rw [withDensity_apply₀ _ hn,withDensity_apply₀ _ hn] at hev
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hp) hf.1.restrict,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hr) hg.1.restrict,hev]

assert_kernel_only weighted_laplace
end TetraStereo.Engine.RingSaddle.Wiener
