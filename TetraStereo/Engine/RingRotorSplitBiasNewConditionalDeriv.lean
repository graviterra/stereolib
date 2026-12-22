import TetraStereo.Engine.RingRotorSplitBiasNewCurvature
import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Right-sided differentiation of a conditional expectation -/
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

theorem derivative_conditional {M : MeasurableSpace Ω} (hm : M ≤ m)
    {f f' g : ℝ → Ω → ℝ} {g' bound : Ω → ℝ}
    (hi : ∀ z, x ≤ z → Integrable (f z) μ)
    (hf : ∀ᵐ ω ∂μ, ∀ z ∈ Icc x (x+1), HasDerivAt (fun t => f t ω) (f' z ω) z)
    (hb : ∀ᵐ ω ∂μ, ∀ z ∈ Icc x (x+1), ‖f' z ω‖ ≤ bound ω)
    (hu : Integrable bound μ)
    (he : ∀ z, x ≤ z → μ[f z | M] =ᵐ[μ] g z)
    (hg : ∀ᵐ ω ∂μ, HasDerivAt (fun t => g t ω) (g' ω) x) :
    μ[f' x | M] =ᵐ[μ] g' := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have hp (n) : 0 < r n := by unfold r; positivity
  have ht (n) : r n ≤ 1 := by
    unfold r
    exact div_le_self zero_le_one (by simp)
  have hr : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hp⟩
  let F := fun n => (r n)⁻¹ • (f (x+r n)-f x)
  have hi' (n) : Integrable (F n) μ :=
    ((hi _ (le_add_of_nonneg_right (hp n).le)).sub (hi _ le_rfl)).const_mul _
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (f' x ω)) :=
    hf.mono fun _ h => (h x ⟨le_rfl,by linarith⟩).tendsto_slope_zero_right.comp hr
  have hbd (n) : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ bound ω := by
    filter_upwards [hf,hb] with ω h h'
    have hsub : Icc x (x+r n) ⊆ Icc x (x+1) := Icc_subset_Icc_right (by gcongr; exact ht n)
    have hd (z) (hz : z ∈ Icc x (x+r n)) := h z (hsub hz)
    obtain ⟨z,hz,heq⟩ := exists_hasDerivAt_eq_slope (fun t => f t ω) (fun t => f' t ω)
      (lt_add_of_pos_right _ (hp n)) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz))
    have hh := h' z (hsub (Ioo_subset_Icc_self hz))
    rw [heq,add_sub_cancel_left,div_eq_inv_mul] at hh
    exact hh
  have hl := tendsto_condExpL1_of_dominated_convergence hm bound (fun n => (hi' n).1) hu hbd hlim
  obtain ⟨v,hv,hvlim⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have heq (n) : (condExpL1 hm μ (F n) : Ω → ℝ) =ᵐ[μ]
      fun ω => (r n)⁻¹ • (g (x+r n) ω - g x ω) := by
    refine (condExp_ae_eq_condExpL1 hm _).symm.trans ?_
    have hpn := le_add_of_nonneg_right (a := x) (hp n).le
    refine (condExp_smul (r n)⁻¹ _ M).trans ?_
    filter_upwards [condExp_sub (hi _ hpn) (hi _ le_rfl) M,
      he _ hpn,he _ le_rfl] with ω h h₁ h₂
    simp only [Pi.smul_apply,h,Pi.sub_apply,h₁,h₂]
  refine (condExp_ae_eq_condExpL1 hm _).trans ?_
  filter_upwards [hvlim,ae_all_iff.mpr heq,hg] with ω h h' hd
  exact tendsto_nhds_unique h ((hd.tendsto_slope_zero_right.comp
    (hr.comp hv.tendsto_atTop)).congr' (Eventually.of_forall fun n => (h' (v n)).symm))

assert_kernel_only derivative_conditional
end TetraStereo.Engine.RingSaddle.Wiener
