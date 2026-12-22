import TetraStereo.Engine.RingRotorSplitWidthMoments

/-! # A second-moment obstruction to an eventual almost sure bound -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K c : ℝ}

theorem second_moment {Y : ℕ → Ω → ℝ} {A D M : ℝ} (ha : 0 ≤ A)
    (hd : A < D) (hm : 0 < M) (hy : ∀ n, Measurable (Y n))
    (hi : ∀ n, Integrable (Y n) μ) (hs : ∀ n, Integrable (fun ω => (Y n ω)^2) μ)
    (hl : ∀ᶠ n in atTop, D ≤ ∫ ω, Y n ω ∂μ)
    (hu : ∀ᶠ n in atTop, (∫ ω, (Y n ω)^2 ∂μ) ≤ M)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Y n ω ≤ A) : False := by
  let ε := (D-A)/(2*M)
  have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by positivity)
  let Z (n : ℕ) (ω : Ω) := max 0 (Y n ω - A - ε * (Y n ω)^2)
  have hz (n : ℕ) : Measurable (Z n) := by unfold Z; fun_prop
  have hb (n : ℕ) (ω : Ω) : ‖Z n ω‖ ≤ 1/ε := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    refine max_le (by positivity) ((le_div_iff₀ hε).mpr ?_)
    nlinarith [sq_nonneg (ε * Y n ω - 1/2),mul_nonneg ha hε.le]
  have ht : Tendsto (fun n => ∫ ω, Z n ω ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1/ε)
      (fun n => (hz n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (hb n)) ?_
    filter_upwards [he] with ω hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with n hn
    exact (max_eq_left (by nlinarith [mul_nonneg hε.le (sq_nonneg (Y n ω))] :
      Y n ω - A - ε * (Y n ω)^2 ≤ 0)).symm
  have heq : ε*M = (D-A)/2 := by unfold ε; field_simp
  obtain ⟨n,hn,hm',hn'⟩ := (hl.and (hu.and (ht.eventually (gt_mem_nhds
    (show (0:ℝ) < (D-A)/2 by linarith))))).exists
  have hz' : Integrable (Z n) μ :=
    (integrable_const (1/ε)).mono ((hz n).aestronglyMeasurable)
      (ae_of_all _ fun ω => (hb n ω).trans (le_abs_self _))
  have h := integral_mono (((hi n).sub (integrable_const A)).sub ((hs n).const_mul ε))
    hz' (show (Y n - (fun _ => A)) - (fun ω => ε*(Y n ω)^2) ≤ Z n from
      fun _ => le_max_right _ _)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (f := fun ω => Y n ω - A) ((hi n).sub (integrable_const A)) ((hs n).const_mul ε),
      integral_sub (hi n) (integrable_const _),integral_const_mul,integral_const] at h
  simp only [probReal_univ,one_smul] at h
  linarith [mul_le_mul_of_nonneg_left hm' hε.le]

assert_kernel_only second_moment
end TetraStereo.Engine.RingSaddle.Width
