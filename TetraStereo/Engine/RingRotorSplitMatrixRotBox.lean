import TetraStereo.Engine.RingRotorSplitMatrixRotPanel

/-! # Interior and Euclidean gaps for open Cartesian reporting cells -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)


lemma zero_box (n : ℕ) (r : Plane) (hz : D.radius n = 0) : D.box n r = {r} := by
  ext q
  simp only [box,Set.mem_preimage,Split.Storage.Device.cell,if_pos hz,Set.mem_singleton_iff]
  exact ⟨fun e => congrArg (WithLp.toLp 2) e,fun e => congrArg WithLp.ofLp e⟩

lemma box_iff {n : ℕ} {r q : Plane} (hp : 0 < D.radius n) :
    q ∈ D.box n r ↔ D.valid n r.ofLp ∧ ‖q.ofLp - r.ofLp‖ < D.radius n := by
  classical
  by_cases h : D.valid n r.ofLp <;>
    simp [box,Split.Storage.Device.cell,hp.ne',h,Metric.mem_ball,dist_eq_norm]

lemma center (n : ℕ) : ∃ r, r ∈ D.box n r := by
  let r := WithLp.toLp 2 (D.origin n)
  refine ⟨r,?_⟩
  rcases (D.nonneg n).eq_or_lt with h|h
  · rw [D.zero_box n r h.symm]
    exact Set.mem_singleton _
  rw [D.box_iff h,sub_self,norm_zero]
  exact ⟨fun _ i => ⟨0,by simp [r,Split.Storage.lattice]⟩,h⟩

lemma inner {n : ℕ} {r q z : Plane} (h : q ∈ D.box n r)
    (hz : ‖z-q‖ < D.radius n - ‖q.ofLp - r.ofLp‖) : z ∈ D.box n r := by
  have hp : 0 < D.radius n := by linarith [norm_nonneg (q.ofLp-r.ofLp),norm_nonneg (z-q)]
  have hh := (D.box_iff hp).mp h
  have he : ‖z.ofLp-q.ofLp‖ ≤ ‖z-q‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (z-q) i
  rw [D.box_iff hp]
  refine ⟨hh.1,?_⟩
  have ht := norm_sub_le_norm_sub_add_norm_sub z.ofLp q.ofLp r.ofLp
  linarith

lemma margin {n : ℕ} {r q : Plane} (h : q ∈ D.box n r) (hp : 0 < D.radius n) :
    0 < D.radius n - ‖q.ofLp-r.ofLp‖ := sub_pos.mpr ((D.box_iff hp).mp h).2

assert_kernel_only center
assert_kernel_only inner
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
