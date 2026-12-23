import TetraStereo.Engine.RingRotorSplitBiasNewLRecord

/-! # Walk recursions for the two first-visit times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

variable (H : Table) {j : ℕ}

structure Stats (j : ℕ) : Prop where
  done : Mean (record j) finish (H.t j)
  done_sq : Mean (record j) (fun s => finish s^2) (H.v j + (H.t j)^2)
  old : Mean (record j) earlier (H.u j)
  old_sq : Mean (record j) (fun s => earlier s^2) (H.w j)
  pred : Mean (record j) (forecast j) (H.u j)
  pred_sq : Mean (record j) (fun s => forecast j s^2) (H.q j + (H.u j)^2)

theorem origin_mean (f : Record → ℝ) : Mean (record 1) f (f origin) := by
  rw [record]
  exact ⟨integrable_dirac (by simp),integral_dirac _ _⟩

theorem initial_stats : Stats H 1 := by
  obtain ⟨a,b,c,d,e⟩ := H.start
  constructor <;> apply (origin_mean _).transfer (fun _ => rfl) <;>
    simp [a,b,c,d,e,finish,earlier,forecast,past,origin]

theorem gap (hj : 1 ≤ j) : H.t j = H.u j + unitTime j := by
  obtain ⟨h,_,u,_⟩ := H.closed hj
  rw [h,u,unitTime]; ring

theorem update_u (hj : 1 ≤ j) : H.u (j+1) = H.u j + unitTime j*chance j := by
  have h := (H.next j hj).2.2.1
  rw [gap H hj] at h
  unfold chance
  field_simp
  linarith

variable {H}

theorem step_done (hj : 1 ≤ j) (h : Stats H j) :
    Mean (record (j+1)) finish (H.t (j+1)) :=
  ((h.done.left (stepLaw j)).add ((mean_time j).right (record j))).step hj
    (fun x => (next_finish x).symm) (H.next j hj).1.symm

theorem step_done_sq (hj : 1 ≤ j) (h : Stats H j) :
    Mean (record (j+1)) (fun s => finish s^2) (H.v (j+1)+(H.t (j+1))^2) := by
  apply (((h.done_sq.left (stepLaw j)).add ((h.done.pair (mean_time j)).scale 2)).add
    ((second_time j).right (record j))).step hj
  · intro x
    rw [next_finish]
    ring
  rw [(H.next j hj).1,(H.next j hj).2.1]
  ring

theorem stay (j : ℕ) : Mean (stepLaw j) (fun z => 1-changed z) (1-chance j) :=
  (Mean.const _ _).sub (mean_change j)

theorem step_old (hj : 1 ≤ j) (h : Stats H j) :
    Mean (record (j+1)) earlier (H.u (j+1)) := by
  apply ((h.done.pair (mean_change j)).add (h.old.pair (stay j))).step hj
    (fun x => (next_earlier x).symm)
  rw [update_u H hj,gap H hj]
  ring

theorem step_old_sq (hj : 1 ≤ j) (h : Stats H j) :
    Mean (record (j+1)) (fun s => earlier s^2) (H.w (j+1)) := by
  apply ((h.done_sq.pair (mean_change j)).add (h.old_sq.pair (stay j))).step hj
  · intro x
    rw [next_earlier]
    unfold changed
    split <;> simp
  unfold chance
  field_simp
  linarith only [(H.next j hj).2.2.2.1]

assert_kernel_only initial_stats
assert_kernel_only step_done_sq
assert_kernel_only step_old_sq
end TetraStereo.Engine.RingSaddle.Lattice.Walk
