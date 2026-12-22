import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Archimedean

/-!
# Tight witnesses for a minimal failure of simultaneous strict comparisons

The ground set I indexes the rivals and W indexes all allowed words.
Strict positivity is a win by the root. A minimal premise means that
no word beats all rivals but deleting any one permits a strict win.
-/
namespace Replication.FiniteBudget
open Finset

variable {I W : Type*} {g : I → W → ℝ}

structure Minimal (g : I → W → ℝ) : Prop where
  blocked : ∀ w, ¬ ∀ i, 0 < g i w
  dropOne : ∀ i, ∃ w, ∀ j, j ≠ i → 0 < g j w

def Contact (g : I → W → ℝ) (b : I → ℝ) (i : I) (w : W) : Prop :=
  g i w = b i ∧ ∀ j, j ≠ i → b j < g j w

variable [Fintype W]

/-- Lower each threshold once, keeping infeasibility and all previous
contacts. An omitted inequality always has a witness to optimize over. -/
theorem relax (h : Minimal g) (A : Finset I) :
    ∃ b : I → ℝ, (∀ i, b i ≤ 0) ∧ (∀ w, ¬ ∀ i, b i < g i w) ∧
      ∀ i ∈ A, ∃ w, Contact g b i w := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => 0, fun _ => le_rfl, h.blocked, fun i hi => by simp at hi⟩
  | @insert i A hi ih =>
      obtain ⟨b, nb, no, old⟩ := ih
      let U := (univ : Finset W).filter fun w => ∀ j, j ≠ i → b j < g j w
      obtain ⟨v, hv⟩ := h.dropOne i
      have ne : U.Nonempty :=
        ⟨v, mem_filter.mpr ⟨mem_univ v, fun j hj => (nb j).trans_lt (hv j hj)⟩⟩
      obtain ⟨w, hw, opt⟩ := exists_max_image U (g i) ne
      have others : ∀ j, j ≠ i → b j < g j w := (mem_filter.mp hw).2
      have le : g i w ≤ b i := by
        apply le_of_not_gt
        intro gt
        apply no w
        intro j
        by_cases hj : j = i
        · subst j
          exact gt
        · exact others j hj
      let c : I → ℝ := fun j => if j = i then g i w else b j
      have same (j : I) (hj : j ≠ i) : c j = b j := if_neg hj
      have ci : c i = g i w := if_pos rfl
      have cb (j : I) : c j ≤ b j := by
        by_cases hj : j = i
        · subst j
          exact ci.le.trans le
        · exact (same j hj).le
      refine ⟨c, fun j => (cb j).trans (nb j), ?_, ?_⟩
      · intro u hu
        have mem : u ∈ U := mem_filter.mpr ⟨mem_univ _, fun j hj =>
          (same j hj) ▸ hu j⟩
        exact (opt u mem).not_gt (ci ▸ hu i)
      · intro j hj
        rcases mem_insert.mp hj with eq | mem
        · subst j
          exact ⟨w, ci.symm, fun k hk => (same k hk).trans_lt (others k hk)⟩
        · obtain ⟨u, eq, props⟩ := old j mem
          have neji : j ≠ i := by
            intro ji
            exact hi (ji ▸ mem)
          exact ⟨u, eq.trans (same j neji).symm,
            fun k hk => (cb k).trans_lt (props k hk)⟩

theorem contacts [Fintype I] (h : Minimal g) :
    ∃ b : I → ℝ, (∀ i, b i ≤ 0) ∧ (∀ w, ¬ ∀ i, b i < g i w) ∧
      ∀ i, ∃ w, Contact g b i w := by
  obtain ⟨b, hb, no, all⟩ := relax h univ
  exact ⟨b, hb, no, fun i => all i (mem_univ i)⟩

#print axioms contacts

end Replication.FiniteBudget
