import TetraStereo.Replication.DelaySunCost
import TetraStereo.Replication.DelaySun
import TetraStereo.Replication.DelayJoint

/-! # Unrestricted integer delay on the 3-sun at forbidden length three -/
noncomputable section
namespace Replication.GraphMargin.DelaySun
open Finset

theorem lower {J : Type*} [Fintype J] (g : Fin 6 → J → ℝ)
    (hg : Legal graph g) (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    44 ≤ ∑ j, w j := by
  obtain ⟨N,d,F,h,cost⟩ := fits_delay graph g hg w hw
  refine le_trans (joint_cost N d h.room ?_ F h.pos h.start h.mono h.bound h.law) cost
  intro i j eq
  have e := h.edge i j (by omega)
  rw [eq] at e
  exact e

universe v

theorem unrestricted :
    Cheapest graph order ∧ (∑ i, paths graph order i) = 44 ∧
    Legal graph (gains (ordered graph order)) ∧
    (∀ i, ∑ j, gains (ordered graph order) i j * (paths graph order j : ℝ) = 1) ∧
    ∀ {J : Type v} [Fintype J] (g : Fin 6 → J → ℝ), Legal graph g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
        (∑ i, paths graph order i) ≤ ∑ j, w j := by
  refine ⟨gap.1,path_value,legal_gains (order_form graph order gap.1.1),?_,?_⟩
  · intro i
    rw [gains_sum (ordered graph order) (fun j => (paths graph order j : ℝ))]
    have he := congrFun (paths_fixed graph order) i
    unfold step at he
    linarith
  · intro J _ g hg w hw
    rw [path_value]
    exact lower g hg w hw

#print axioms lower
#print axioms unrestricted
end Replication.GraphMargin.DelaySun
