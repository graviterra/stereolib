import TetraStereo.Engine.RingRotorSplitWidthMoments
import TetraStereo.Engine.RingRotorSplitResponseTopology

/-! # A polygon on the whole time line by local finite sums -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width
variable {Ω : Type*}

def spline (x : ℕ → ℝ) (t : ℝ) :=
  ∑' i : ℕ, min 1 (max 0 (t-i)) * x i

theorem spline_local (x : ℕ → ℝ) {t : ℝ} {n : ℕ} (ht : t ≤ n) :
    spline x t = ∑ i ∈ Finset.range n, min 1 (max 0 (t-i)) * x i := by
  apply tsum_eq_sum
  intro i hi
  have hn : n ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
  have hi' : t ≤ i := ht.trans (by exact_mod_cast hn)
  simp [max_eq_left (sub_nonpos.mpr hi')]

theorem spline_joint : Continuous (Function.uncurry spline) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨n,hn⟩ := exists_nat_gt p.2
  let g := fun p : (ℕ → ℝ) × ℝ =>
    ∑ i ∈ Finset.range n, min 1 (max 0 (p.2-i)) * p.1 i
  have hg : Continuous g := by unfold g; fun_prop
  refine hg.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt (gt_mem_nhds hn)] with q hq
  exact spline_local q.1 (le_of_lt hq)

theorem spline_value (x : ℕ → ℝ) {t : ℝ} {j : ℕ}
    (h : t ∈ Icc (j:ℝ) (j+1)) :
    spline x t = (∑ i ∈ Finset.range j, x i) + (t-j)*x j := by
  rw [spline_local x (n := j+1) (by push_cast; exact h.2),Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hu : 1 ≤ t-i := by linarith [h.1]
    simp [min_eq_left (hu.trans (le_max_right _ _))]
  rw [max_eq_right (sub_nonneg.mpr h.1),min_eq_right (by linarith [h.2] : t-j ≤ 1)]

assert_kernel_only spline_joint
assert_kernel_only spline_value
end TetraStereo.Engine.RingSaddle.Width
