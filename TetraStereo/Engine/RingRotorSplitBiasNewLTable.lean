import TetraStereo.Engine.RingRotorSplitBiasNewLStats

/-! # Record moments and corrected predictor variances -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

variable {H : Table} {j : ℕ}

theorem step_pred (hj : 1 ≤ j) (h : Stats H j) :
    Mean (record (j+1)) (forecast (j+1)) (H.u (j+1)) :=
  ((h.pred.left (stepLaw j)).add (((mean_change j).scale (unitTime j)).right
    (record j))).step hj (fun x => (next_forecast j x).symm) (update_u H hj).symm

theorem step_pred_sq (hj : 1 ≤ j) (h : Stats H j) :
    Mean (record (j+1)) (fun s => forecast (j+1) s^2) (H.q (j+1)+(H.u (j+1))^2) := by
  apply (((h.pred_sq.left (stepLaw j)).add ((h.pred.pair (mean_change j)).scale
    (2*unitTime j))).add (((mean_change j).scale (unitTime j ^ 2)).right (record j))).step hj
  · intro x
    rw [next_forecast]
    unfold changed
    split <;> ring
  rw [(H.next j hj).2.2.2.2,update_u H hj]
  unfold chance
  ring

theorem stats (H : Table) (hj : 1 ≤ j) : Stats H j := by
  induction j,hj using Nat.le_induction with
  | base => exact initial_stats H
  | succ j hj ih =>
    exact ⟨step_done hj ih,step_done_sq hj ih,step_old hj ih,step_old_sq hj ih,
      step_pred hj ih,step_pred_sq hj ih⟩

def spread {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :=
  (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ)^2

theorem spread_table (H : Table) (hj : 1 ≤ j) :
    spread (record j) finish = H.v j ∧
    spread (record j) earlier = H.w j-H.u j^2 ∧
    spread (record j) (forecast j) = H.q j ∧
    spread (record j) (fun x => forecast j x + unitTime j) = H.q j := by
  have h := stats H hj
  unfold spread
  have hm := h.pred.add (Mean.const (record j) (unitTime j))
  have he : Mean (record j) (fun x => (forecast j x+unitTime j)^2)
      (H.q j+(H.u j+unitTime j)^2) :=
    ((h.pred_sq.add (h.pred.scale (2*unitTime j))).add
      (Mean.const (record j) (unitTime j^2))).transfer (fun x => by ring) (by ring)
  rw [h.done_sq.2,h.done.2,h.old_sq.2,h.old.2,h.pred_sq.2,h.pred.2,he.2,hm.2]
  simp

assert_kernel_only stats
assert_kernel_only spread_table
end TetraStereo.Engine.RingSaddle.Lattice.Walk
