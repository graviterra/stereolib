import TetraStereo.Engine.RingRotorSplitWidthCutoff

/-! # One event for all polynomial and stretched exponential meshes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K c : ℝ}

def growth (k : ℕ) := 1/2 + 1 / ((k:ℝ) + 1)

theorem growth_limit : Tendsto growth atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  unfold growth
  simpa only [add_zero] using ht.const_add (1/2:ℝ)

def Sharp (y : ℕ → ℝ) : Prop :=
  (∀ g : ℕ → ℝ, (∃ a : ℝ, ∀ᶠ n in atTop, g n ≤ a * √n) →
    ¬ Summable (fun n => exp (y n - g n))) ∧
  (∀ g : ℕ → ℝ, (∃ c γ : ℝ, 0 < c ∧ 1/2 < γ ∧ ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^γ ≤ g n) →
    Summable (fun n => exp (y n - g n)))

theorem WalkLaw.sharp (h : WalkLaw μ X K) (hK : 0 < K) :
    ∀ᵐ ω ∂μ, Sharp (fun n => walk X n ω) := by
  have h₁ : ∀ᵐ ω ∂μ, ∀ k : ℕ, ω ∉ bounded X (fun n => k * √n) :=
    ae_all_iff.mpr fun k => measure_eq_zero_iff_ae_notMem.mp (h.crosses k)
  have h₂ : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      Summable (fun n => exp (walk X n ω - 1*(n:ℝ)^(growth k))) :=
    ae_all_iff.mpr fun k => h.fast hK (by
      unfold growth
      exact lt_add_of_pos_right _ (by positivity)) one_pos
  filter_upwards [h₁,h₂] with ω hω hω'
  constructor
  · rintro g ⟨a,ha⟩ hs
    obtain ⟨k,hk⟩ := exists_nat_gt a
    apply hω k
    refine ⟨0,?_⟩
    filter_upwards [ha,hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
    have hl := exp_lt_one_iff.mp hn'
    linarith [mul_le_mul_of_nonneg_right hk.le (sqrt_nonneg (n:ℝ))]
  · rintro g ⟨a,γ,ha,hγ,hg⟩
    obtain ⟨k,hk⟩ := (growth_limit.eventually (gt_mem_nhds hγ)).exists
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hk)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply (hω' k).of_norm_bounded_eventually_nat
    filter_upwards [hg,ht.eventually (eventually_ge_atTop (1/a)),eventually_gt_atTop 0] with n hn ht' hp
    have hl : 1*(n:ℝ)^growth k ≤ a*(n:ℝ)^γ := by
      have he := (div_le_iff₀ ha).mp ht'
      change 1 ≤ (n:ℝ)^(γ-growth k) * a at he
      rw [rpow_sub (by positivity)] at he
      rw [div_mul_eq_mul_div] at he
      exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)^growth k)).mp he |>.trans_eq (mul_comm _ _)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (sub_le_sub_left (hl.trans hn) _)

assert_kernel_only WalkLaw.sharp
end TetraStereo.Engine.RingSaddle.Width
