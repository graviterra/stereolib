import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Truncating at the last paid position

Remove a largest gain and charge it against the budget. Repeating
this argument produces a positive cap without ordering the positions
or imposing any condition on equal gains.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem prefix_cap {J : Type*} [DecidableEq J] (g : J → ℝ)
    (W : Finset J) (k : ℕ) (D : ℝ) (hk : 0 < k)
    (large : D < ∑ j ∈ W, g j)
    (small : ∀ V ⊆ W, V.card < k → ∑ j ∈ V, g j ≤ D) :
    ∃ c : ℝ, 0 < c ∧ (∃ j ∈ W, g j = c) ∧
      (k:ℝ)-1 < ∑ j ∈ W, min 1 (g j / c) := by
  induction k generalizing W D with
  | zero => omega
  | succ k ih =>
    have hD : 0 ≤ D := by simpa using small ∅ (empty_subset _) (by simp)
    have hw : W.Nonempty := by
      by_contra e
      rw [not_nonempty_iff_eq_empty.mp e, sum_empty] at large
      exact hD.not_gt large
    obtain ⟨j,hj,mj⟩ := exists_max_image W g hw
    have hp : 0 < g j := by
      by_contra! h
      exact (hD.trans_lt large).not_ge (sum_nonpos fun v hv => (mj v hv).trans h)
    by_cases z : k = 0
    · subst k
      refine ⟨g j,hp,⟨j,hj,rfl⟩,?_⟩
      have eq : (∑ v ∈ W, min 1 (g v / g j)) = (∑ v ∈ W, g v) / g j := by
        simp only [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro v hv
        rw [← div_eq_mul_inv]
        exact min_eq_right ((div_le_one hp).mpr (mj v hv))
      rw [eq]
      simpa using div_pos (hD.trans_lt large) hp
    have l : D - g j < ∑ v ∈ W.erase j, g v := by
      rw [← add_sum_erase _ g hj] at large
      linarith
    have s (V : Finset J) (sub : V ⊆ W.erase j) (card : V.card < k) :
        ∑ v ∈ V, g v ≤ D - g j := by
      have out : j ∉ V := fun h => notMem_erase _ _ (sub h)
      have b := small (insert j V) (insert_subset hj (sub.trans (erase_subset _ _)))
        (by rw [card_insert_of_notMem out]; omega)
      rw [sum_insert out] at b
      linarith
    obtain ⟨c,hc,⟨v,hv,ev⟩,bc⟩ := ih _ _ (Nat.pos_of_ne_zero z) l s
    have hv' := (mem_erase.mp hv).2
    refine ⟨c,hc,⟨v,hv',ev⟩,?_⟩
    have hle : c ≤ g j := ev ▸ mj v hv'
    rw [← add_sum_erase _ _ hj,min_eq_left ((one_le_div hc).mpr hle)]
    push_cast
    linarith

#print axioms prefix_cap
end Replication.GraphMargin
