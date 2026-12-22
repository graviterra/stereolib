import TetraStereo.Engine.RingRotorSplitWidthTail

/-! # Two exponential moments on the square-root scale -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K c : ℝ}

structure WalkLaw (μ : Measure Ω) (X : ℕ → Ω → ℝ) (K : ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  independent : iIndepFun X μ
  same : ∀ i, IdentDistrib (X i) (X 0) μ μ
  support : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K
  center : (∫ ω, X 0 ω ∂μ) = 0
  positive : 0 < variance (X 0) μ

def coefficient (K : ℝ) : ℝ≥0 := (‖K - -K‖₊/2)^2

theorem WalkLaw.subG (h : WalkLaw μ X K) (n : ℕ) :
    HasSubgaussianMGF (walk X n) (n * coefficient K) μ := by
  have h₀ : HasSubgaussianMGF (X 0) (coefficient K) μ :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (h.meas 0).aemeasurable
      (by simpa [abs_le,mem_Icc] using h.support) h.center
  have ha := HasSubgaussianMGF.sum_of_iIndepFun h.independent
    (s := Finset.range n) (c := fun _ => coefficient K)
    (fun i _ => h₀.congr_identDistrib (h.same i).symm)
  simpa [walk,nsmul_eq_mul] using ha

theorem WalkLaw.high (h : WalkLaw μ X K) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    mgf (walk X n) μ (t/√n) ≤ exp (coefficient K * t^2 / 2) := by
  apply ((h.subG n).mgf_le _).trans_eq
  congr 1
  push_cast
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp

theorem WalkLaw.low (h : WalkLaw μ X K) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, exp (t^2*variance (X 0) μ/8) ≤ mgf (walk X n) μ (t/√n) := by
  have ht : Tendsto (fun n : ℕ => t/√n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : Tendsto (fun n : ℕ => |t/√n| * K) atTop (𝓝 0) := by
    simpa using ht.abs.mul_const K
  have hb : Tendsto (fun n : ℕ => (t/√n)^2 * variance (X 0) μ /8) atTop (𝓝 0) := by
    simpa using ((ht.pow 2).mul_const (variance (X 0) μ)).div_const 8
  filter_upwards [ha.eventually (gt_mem_nhds zero_lt_one),hb.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),eventually_gt_atTop 0] with n he hf hn
  let a := (t/√n)^2 * variance (X 0) μ /8
  have hl : exp a ≤ 1 + 2*a := by
    have ha₀ : 0 ≤ a := by unfold a; have := h.positive; positivity
    have ha₁ : a < 1/2 := hf
    have hu : 1 ≤ (1 + 2*a) * exp (-a) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a))
        (show 0 ≤ 1+2*a by positivity))
      nlinarith
    rwa [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at hu
  have hj : exp a ≤ mgf (X 0) μ (t/√n) :=
    hl.trans (by
      apply le_trans _ (mgf_floor (h.meas 0) h.support h.center he.le)
      unfold a
      linarith)
  have hw : walk X n = ∑ i ∈ Finset.range n, X i := by
    funext ω
    simp [walk,Finset.sum_apply]
  rw [hw,mgf_sum_of_identDistrib h.meas h.independent
    (fun i _ j _ => (h.same i).trans (h.same j).symm) (Finset.mem_range.mpr hn),
    Finset.card_range]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le hj n)
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  unfold a
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp

assert_kernel_only WalkLaw.low
assert_kernel_only WalkLaw.high
end TetraStereo.Engine.RingSaddle.Width
