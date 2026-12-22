import TetraStereo.Engine.RingRotorSplitWidthSeries

/-! # Uniform log-sum bounds for opposite extrema -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

/-- A positive summand evaluated at a clock sample can include
a polynomially varying factor, accounted for by the budget b. -/
structure Panel (n : ℕ) (V : Fin (n+1) → ℝ) (s b y : ℝ) : Prop where
  all : ∀ i, 0 ≤ V i ∧ V i ≤ exp (s*y+b)
  one : ∃ i, exp (s*y-b) ≤ V i

def scaled (n : ℕ) (V : Fin (n+1) → ℝ) (s : ℝ) := log (∑ i, V i) / s

theorem Panel.finite_bound {n : ℕ} {V : Fin (n+1) → ℝ} {s b y : ℝ}
    (h : Panel n V s b y) (hs : 0 < s) :
    |scaled n V s - y| ≤ (b + log ((n:ℝ)+1))/s := by
  obtain ⟨i,hi⟩ := h.one
  have hl := hi.trans (Finset.single_le_sum (f := V) (fun j _ => (h.all j).1) (Finset.mem_univ i))
  have hh : ∑ i, V i ≤ ((n:ℝ) + 1) * exp (s*y+b) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h.all j).2)
  have hu := Real.log_le_log ((exp_pos _).trans_le hl) hh
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at hu
  have hd := Real.log_le_log (exp_pos _) hl
  rw [log_exp] at hd
  have hn : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  unfold scaled
  rw [div_sub' hs.ne', abs_div,abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem error_limit {a b v : ℝ} :
    Tendsto (fun n : ℕ => (a + b*log ((n:ℝ)+1))/√(((n:ℝ)+1)*v)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hd := Real.tendsto_sqrt_atTop.comp ht
  have hr : Tendsto (fun n : ℕ => log ((n:ℝ)+1) / √((n:ℝ)+1)) atTop (𝓝 0) := by
    simp_rw [sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp ht
  have ha : Tendsto (fun n : ℕ => a/√((n:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hd
  have H := (ha.add (hr.const_mul b)).div_const (√v)
  simp only [mul_zero,add_zero,zero_div] at H
  apply H.congr
  intro n
  rw [sqrt_mul (by positivity)]
  ring

assert_kernel_only Panel.finite_bound
assert_kernel_only error_limit
end TetraStereo.Engine.RingSaddle.Width
