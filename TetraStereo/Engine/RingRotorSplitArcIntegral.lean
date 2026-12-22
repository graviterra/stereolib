import TetraStereo.Engine.RingRotorSplitArcRoots

/-! # Integrating the infinitesimal crossing probability -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.Experiment
open Launch.FiniteShift Mesh
variable {ι : Type} [Fintype ι] (E : Experiment ι) {s t : ℝ}

def mesh_prob (s t : ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1),
  E.odds (node s t n i) (node s t n (i+1))

theorem mesh_limit (h : s < t) :
    Tendsto (E.mesh_prob s t) atTop (𝓝 (E.primitive s t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := sub_pos.mpr h
  let r := ε / 2 / (t-s)
  obtain ⟨δ,hδ,hd⟩ := E.mesh_tol s t (show 0 < r by unfold r; positivity)
  filter_upwards [(fine s t).eventually (gt_mem_nhds hδ)] with n hn
  let a := node s t n
  let f := fun i => E.primitive s (a i)
  have hb : ∑ i ∈ Finset.range (n+1), (f (i+1) - f i) = E.primitive s t := by
    rw [Finset.sum_range_sub]
    simp [f,a,primitive]
  have hg : ∑ i ∈ Finset.range (n+1), (a (i+1) - a i) = t-s := by
    rw [Finset.sum_range_sub]
    simp [a]
  rw [Real.dist_eq,mesh_prob,← hb,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun i => r * (a (i+1)-a i)) ?_) ?_
  · intro i hi
    have hl : i+1 ≤ n+1 := Finset.mem_range.mp hi
    exact hd _ _ (by simpa using (Mesh.mono h n).monotone (Nat.zero_le i))
      (Mesh.mono h n (Nat.lt_succ_self i)) (by simpa using (Mesh.mono h n).monotone hl)
      (by rw [step]; exact le_of_lt hn)
  · rw [← Finset.mul_sum,hg,show r*(t-s) = ε/2 from div_mul_cancel₀ _ hp.ne']
    exact half_lt_self hε

assert_kernel_only mesh_limit
end TetraStereo.Engine.RingSaddle.Spectral.Experiment
