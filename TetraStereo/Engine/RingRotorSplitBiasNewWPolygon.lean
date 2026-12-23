import TetraStereo.Engine.RingRotorSplitWidthNodes

/-! # Polygonal interpolation depends continuously on all node values -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
variable {n j : ℕ}

/-- A sum of clamped affine increments. This is continuous jointly
in time and the node values, including every shared knot. -/
def polyValue (n : ℕ) (a : ℕ → ℝ) (t : Interval) :=
  a 0 + ∑ i ∈ Finset.range n,
    min 1 (max 0 (t.val * n - i)) * (a (i+1)-a i)

theorem poly_joint (n : ℕ) : Continuous (Function.uncurry (polyValue n)) := by
  unfold Function.uncurry polyValue
  fun_prop

def polygon (n : ℕ) (a : ℕ → ℝ) : C(Interval,ℝ) :=
  ⟨polyValue n a, (poly_joint n).comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_polygon (n : ℕ) : Continuous (polygon n) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (poly_joint n)

theorem polygon_eval (_hn : 0 < n) (a : ℕ → ℝ) (t : Interval) {j : ℕ} (hj : j < n)
    (h : t.val*n ∈ Icc (j:ℝ) (j+1)) :
    polygon n a t = (1-(t.val*n-j))*a j + (t.val*n-j)*a (j+1) := by
  let f := fun i : ℕ => min 1 (max 0 (t.val*n-i)) * (a (i+1)-a i)
  have ha : ∑ i ∈ Finset.range (j+1), f i = ∑ i ∈ Finset.range n, f i := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hj))
    intro i _ hi
    have hi' : j+1 ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
    have ht : t.val*n ≤ i := h.2.trans (by exact_mod_cast hi')
    simp [f,max_eq_left (sub_nonpos.mpr ht)]
  have hb : ∑ i ∈ Finset.range j, f i = a j - a 0 := by
    rw [← Finset.sum_range_sub a j]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hu : 1 ≤ t.val*n-i := by linarith [h.1]
    simp [f,min_eq_left (hu.trans (le_max_right _ _))]
  have hc : f j = (t.val*n-j)*(a (j+1)-a j) := by
    unfold f
    rw [max_eq_right (sub_nonneg.mpr h.1),min_eq_right (by linarith [h.2] : t.val*n-j ≤ 1)]
  change a 0 + ∑ i ∈ Finset.range n, f i = _
  rw [← ha,Finset.sum_range_succ,hb,hc]
  ring

assert_kernel_only continuous_polygon
assert_kernel_only polygon_eval
end TetraStereo.Engine.RingSaddle.Width
