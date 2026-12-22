import TetraStereo.Replication.GraphPrices
import TetraStereo.Replication.GraphSupply
import TetraStereo.Replication.GraphSeed

/-!
# Allowances for graph reduction

Unit row totals always suffice. Integer words also permit smaller
positive allowances at a two-way edge, controlled by its denominators.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x d : I → ℝ}

structure Ready (G : Graph I) (L : I → I → ℝ) (d : I → ℝ) : Prop where
  form : Form G L
  pos : ∀ i, 0 < d i
  mixed : ∀ i j, Mixed L i j → Ration (G.q i j) (L i j) (L j i) (d i) (d j)
  pure : ∀ i, (∀ j, ¬ Mixed L i j) → 1 ≤ d i

omit [Fintype I] in
lemma unit_ready (h : Form G L) : Ready G L (fun _ => 1) := by
  refine ⟨h,fun _ => one_pos,?_,fun _ _ => le_rfl⟩
  intro i j _
  obtain ⟨s,hl,hk⟩ := h.2 i j
  exact ⟨s,hl,hk,by rw [one_mul]; exact_mod_cast (show 1 ≤ s.a from s.ha),
    by rw [one_mul]; exact_mod_cast (show 1 ≤ s.d from s.hd)⟩

lemma Ready.row (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (i j : I) : d i + L i j*x j ≤ x i := by
  refine le_trans ?_ (congrFun he i).le
  exact add_le_add le_rfl (single_le_sum (f := fun r => L i r*x r)
    (fun r _ => mul_nonneg (h.form.2 i r).cell.nn (hx r)) (mem_univ j))

lemma Ready.pair (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    {i j k : I} (mj : Mixed L i j) (mk : Mixed L i k) : j = k := by
  apply strict_matching h.form hx _ mj mk
  intro u
  have en := congrFun he u
  unfold supply at en
  linarith [h.pos u]

variable [DecidableEq I]

def reset (d : I → ℝ) (i j u : I) : ℝ := if u = i ∨ u = j then 1 else d u

omit [Fintype I] in
lemma reset_pos (h : Ready G L d) (i j k : I) : 0 < reset d i j k := by
  unfold reset
  split
  · exact one_pos
  · exact h.pos k

#print axioms unit_ready
#print axioms Ready.pair
end Replication.GraphMargin
