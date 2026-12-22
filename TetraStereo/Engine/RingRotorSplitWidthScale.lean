import TetraStereo.Engine.RingRotorSplitWidthBoth
import TetraStereo.Engine.RingRotorSplitStorageCompact

/-! # From log timing ratios to actual pre-thermostat corrections -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

open Split Split.Storage
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (H : CompactSteps S)
  {y : ℕ → ℝ} (hy : ∀ i, S.a (i+1) / S.b (i+1) = exp (y i))
include H hy

theorem telescope (n : ℕ) :
    |scale S n| = S.b n / S.b 0 * exp (∑ i ∈ Finset.range n, y i) := by
  induction n with
  | zero => simp [scale,(H.second 0).ne']
  | succ n ih =>
    rw [scale,Finset.prod_range_succ,abs_mul,← scale,ih,abs_neg,
      abs_of_pos (div_pos (H.step _) (H.second _)),Finset.sum_range_succ,exp_add,← hy]
    have hb := H.second n
    have hc := H.second (n+1)
    field_simp

theorem weighted (m : ℕ → ℝ) :
    Summable (fun n => m n / |scale S n|) ↔
      Summable (fun n => m n * exp (-(∑ i ∈ Finset.range n, y i))) := by
  have he (n : ℕ) :
      m n * exp (-(∑ i ∈ Finset.range n, y i)) = S.b n / S.b 0 * (m n / |scale S n|) := by
    rw [telescope H hy,exp_neg]
    have h := H.second n
    have h' := H.second 0
    field_simp
  constructor
  · intro hs
    refine (hs.norm.mul_left (H.hi / S.b 0)).of_norm_bounded_eventually_nat ?_
    filter_upwards with n
    rw [he,norm_mul,Real.norm_of_nonneg (div_pos (H.second n) (H.second 0)).le]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (H.b n).2 (H.second 0).le) (norm_nonneg _)
  · intro hs
    refine (hs.norm.mul_left (S.b 0 / H.lo)).of_norm_bounded_eventually_nat ?_
    filter_upwards with n
    rw [he,norm_mul,Real.norm_of_nonneg (div_pos (H.second n) (H.second 0)).le,← mul_assoc]
    have hh : 1 ≤ S.b 0 / H.lo * (S.b n / S.b 0) := by
      have hb := H.second 0
      have hl := H.hlo
      field_simp
      exact (H.b n).1
    exact le_mul_of_one_le_left (norm_nonneg _) hh

assert_kernel_only telescope
assert_kernel_only weighted
end TetraStereo.Engine.RingSaddle.Width
