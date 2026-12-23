import TetraStereo.Engine.RingRotorSplitBiasNewFPanel

/-! # Hölder scaling of finite kick information -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

theorem factor_cost {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    cost P.κ s x = |x|^P.κ * (|x| / (s+|x|))^(2-P.κ) := by
  by_cases hx : x = 0
  · simp [hx,cost,Real.zero_rpow P.small.ne']
  have hm := abs_pos.mpr hx
  rw [cost,Real.div_rpow hm.le (by positivity),← mul_div_assoc,← Real.rpow_add hm]
  simp

theorem shrink {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) :
    cost P.κ s (a*x) ≤ a^P.κ * cost P.κ s x := by
  rw [P.factor_cost hs,P.factor_cost hs,abs_mul,abs_of_nonneg ha,
    Real.mul_rpow ha (abs_nonneg _),← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (sub_nonneg.mpr P.large.le)
  by_cases hx : a * |x| = 0
  · rw [hx,zero_div]; positivity
  have h : 0 < a*|x| := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  have hl : a*|x| ≤ |x| := mul_le_of_le_one_left (abs_nonneg _) ha'
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hl hs]

theorem energy_shrink {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (b : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) :
    P.energy s b (a*x) ≤ a^P.κ * P.energy s b x := by
  unfold energy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [mul_left_comm]; exact P.shrink (hs i) ha ha' _

theorem energy_grow {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (b : ι → ℝ)
    {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    a^P.κ * P.energy s b x ≤ P.energy s b (a*x) := by
  have hp := one_pos.trans_le ha
  have h := P.energy_shrink hs b (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ ha) (a*x)
  rw [inv_mul_cancel_left₀ hp.ne',Real.inv_rpow hp.le,← div_eq_inv_mul] at h
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

theorem energy_mono {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (b : ι → ℝ) {x y : ℝ}
    (h : |x| ≤ |y|) : P.energy s b x ≤ P.energy s b y := by
  apply Finset.sum_le_sum
  intro i _
  apply cost_mono P.small.le P.large.le (hs i)
  rw [abs_mul,abs_mul]
  gcongr

theorem energy_abs {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (b : ι → ℝ) (x : ℝ) :
    P.energy s b |x| = P.energy s b x := by
  apply le_antisymm <;> apply P.energy_mono hs b <;> simp

theorem cost_pure (x : ℝ) : cost P.κ 0 x = |x|^P.κ := by
  by_cases hx : x = 0
  · simp [hx,cost,Real.zero_rpow P.small.ne']
  rw [P.factor_cost le_rfl,zero_add,div_self (abs_pos.mpr hx).ne',Real.one_rpow,mul_one]

theorem energy_continuous {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (b : ι → ℝ) :
    Continuous (P.energy s b) := by
  unfold energy
  apply continuous_finset_sum
  intro i _
  rcases (hs i).eq_or_lt with h|h
  · simp only [← h,P.cost_pure]
    exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr P.small.le
  unfold cost
  exact Continuous.div (by fun_prop)
    (Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)) fun _ => by positivity

assert_kernel_only energy_shrink
assert_kernel_only energy_grow
assert_kernel_only energy_continuous
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
