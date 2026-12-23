import TetraStereo.Engine.RingRotorSplitBiasNewVPack

/-! # Maximal finite energy-separated nets on a bounded parameter ball -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Pointwise

variable {s : ι → ℝ} {b : ι → E →L[ℝ] ℝ}


variable [FiniteDimensional ℝ E]
theorem finite_net (hs : ∀ i, 0 ≤ s i) (b : ι → E →L[ℝ] ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ I : Finset E, P.packed s b m I ∧
      ∀ x : E, ‖x‖ ≤ m → ∃ i ∈ I, P.work s b (i-x) ≤ 1 := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:E) m).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self hm.le⟩ (P.work_continuous hs b).continuousOn
  let R := max 1 (P.work s b x)
  obtain ⟨N,hN⟩ := exists_nat_gt (P.growth (Module.finrank ℝ E) R)
  let A := fun n => ∃ I : Finset E, P.packed s b m I ∧ I.card = n
  have hA (I : Finset E) (hi : P.packed s b m I) : I.card ≤ N := by
    have hb (i : E) (h : i ∈ I) : P.work s b (0-i) ≤ R := by
      rw [P.work_flip,sub_zero]
      exact (hx (by rw [Metric.mem_closedBall,dist_zero_right]; exact hi.1 i h)).trans
        (le_max_right _ _)
    have hp := (P.packing hs hm (le_max_left 1 (P.work s b x)) hi
      (by simpa using hm.le : ‖(0:E)‖ ≤ m) hb).trans hN.le
    exact_mod_cast hp
  have ha : A 0 := ⟨∅,by simp [packed],rfl⟩
  obtain ⟨I,hI,hcard⟩ := Nat.findGreatest_spec (Nat.zero_le N) ha
  refine ⟨I,hI,?_⟩
  intro z hz
  by_contra! h
  have hz' : z ∉ I := by
    intro h₁
    have h₂ := h z h₁
    norm_num [P.work_zero] at h₂
  have hnew : P.packed s b m (insert z I) := by
    constructor
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hz
      exact hI.1 _ hj
    intro i hi j hj he
    rcases Finset.mem_insert.mp hi with rfl|hi₁ <;>
      rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (he rfl).elim
    · rw [P.work_flip]; exact h _ hj
    · exact h _ hi₁
    · exact hI.2 _ hi₁ _ hj he
  have hh := Nat.le_findGreatest (hA _ hnew) (show A (insert z I).card from ⟨_,hnew,rfl⟩)
  rw [Finset.card_insert_of_notMem hz',hcard] at hh
  exact (Nat.not_succ_le_self _) hh

assert_kernel_only finite_net
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
