import TetraStereo.Engine.RingRotorSplitWidthEarly
import TetraStereo.Engine.RingRotorSplitStorageDiameter

/-! # Matching physical drift products to one unshifted walk -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {ι : Type*} [Fintype ι] {S : Schedule ι} {x : ℕ → ℝ} {K c C : ℝ}
    (H : CompactSteps S)
    (hx : ∀ j, S.a j / S.b j = exp (x j))

include H hx

theorem drift_physical (j : ℕ) :
    |scale S j| = S.b j / S.b 0 * exp (walkSum x j + (x j - x 0)) := by
  have he : ∑ i ∈ Finset.range j, x (i+1) = walkSum x j + (x j - x 0) := by
    have h := Finset.sum_range_succ' x j
    rw [Finset.sum_range_succ] at h
    unfold walkSum
    linarith
  rw [← he]
  exact telescope H (fun i => hx (i+1)) j

variable (hk : ∀ j, |x j| ≤ K)
    (hc : 0 < c) (hl : c ≤ H.lo) (hu : H.hi ≤ C)

def slack (K c C : ℝ) := log (C / c) + 2*K

include hk hc hl hu in
theorem drift_bounds (j : ℕ) :
    exp (walkSum x j - slack K c C) ≤ |scale S j| ∧
    |scale S j| ≤ exp (walkSum x j + slack K c C) := by
  have hb := hc.trans_le hl
  have hC := H.hhi.trans_le hu
  have hm : c/C ≤ S.b j / S.b 0 := div_le_div₀ (H.second j).le
    (hl.trans (H.b j).1) (H.second 0) ((H.b 0).2.trans hu)
  have hm' : S.b j / S.b 0 ≤ C/c := div_le_div₀ hC.le ((H.b j).2.trans hu)
    hc (hl.trans (H.b 0).1)
  rw [drift_physical H hx]
  have hp := abs_le.mp (hk j)
  have hq := abs_le.mp (hk 0)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
    have he : c / C = exp (-log (C/c)) := by
      rw [exp_neg,exp_log (by positivity),inv_div]
    rw [he,← exp_add,exp_le_exp]
    unfold slack
    linarith
  · refine (mul_le_mul_of_nonneg_right hm' (exp_pos _).le).trans ?_
    have he := exp_le_exp.mpr
      (show log (C/c)+(walkSum x j+(x j-x 0)) ≤ walkSum x j + slack K c C by
        unfold slack; linarith)
    rwa [exp_add,exp_log (by positivity)] at he

assert_kernel_only drift_physical
assert_kernel_only drift_bounds

end TetraStereo.Engine.RingSaddle.Width
