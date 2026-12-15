import TetraStereo.Combinatorics.UniversalCellGraphCover
import TetraStereo.Combinatorics.UniversalEnergyComponentCountFibre
import TetraStereo.Combinatorics.UniversalJoin

/-!
# Symbolic endpoint and adjacency tests

A closure query holds the parameter fixed, quantifies one positive
radius and allows a fresh point of the opposite piece at each radius.
Only the spatial coordinates and radius are eliminated.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Energy Energy.ComponentCount Energy.Scale Set

variable {α β σ : Type}

def endpointF (x : α → Expr β) (r : β) (c : Formula (α ⊕ β)) : Formula β :=
  (Join.substF (Sum.elim (fun i => (x i).rename Sum.inr) (Expr.var ∘ Sum.inr)) c).rename
    (Sum.elim (fun _ => r) id)

theorem endpointF_iff (x : α → Expr β) (r : β) (c : Formula (α ⊕ β)) (b : β → ℝ) :
    (endpointF x r c).Holds b ↔ (fun i => (x i).eval b) ∈ fibre c b := by
  rw [endpointF,Formula.holds_rename,Join.holds_substF]
  have eq : (fun i : α ⊕ β =>
      (Sum.elim (fun i => (x i).rename Sum.inr) (Expr.var ∘ Sum.inr) i).eval
        (b ∘ Sum.elim (fun _ : α => r) id)) = Sum.elim (fun i => (x i).eval b) b := by
    funext i
    cases i with
    | inl j => simp only [Sum.elim_inl,Expr.eval_rename]; rfl
    | inr j => rfl
  rw [eq]
  rfl

variable [DecidableEq α] (xs : List α)

def closePointF [DecidableEq σ] (c : Formula (α ⊕ β)) (u : α → σ) (p : β → σ) (t : σ) :=
  someF xs t (.and (fibreF c p) (ltF xs (Sum.inr ∘ u) Sum.inl (.var (.inr t))))

variable [DecidableEq β]

def limitF (r : β) (c : Formula (α ⊕ β)) : Formula (α ⊕ β) :=
  everyF [()] (.inr r) ((Formula.lt 0 (.var (.inl ()))).imp
    (closePointF xs c (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) (.inl ())))

def hitsF (r : β) (c d : Formula (α ⊕ β)) : Formula β :=
  someF xs r (.and c (limitF xs r d))

def edgeF (r : β) (c d : Formula (α ⊕ β)) : Formula β :=
  .or (hitsF xs r c d) (hitsF xs r d c)

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

omit [DecidableEq β] in
theorem closePointF_iff [DecidableEq σ] (c : Formula (α ⊕ β))
    (u : α → σ) (p : β → σ) (t : σ) (ρ : σ → ℝ) (ht : 0 < ρ t) :
    (closePointF xs c u p t).Holds ρ ↔
      ∃ w ∈ fibre c (ρ ∘ p), dist (ρ ∘ u) w < ρ t := by
  rw [closePointF,someF_iff _ full]
  apply exists_congr
  intro w
  rw [Formula.Holds,fibreF_iff,ltF_iff xs full _ _ (Expr.var (Sum.inr t)) (Sum.elim w ρ) ht]
  rfl

theorem limitF_iff (r : β) (c : Formula (α ⊕ β)) (b : β → ℝ) (z : α → ℝ) :
    (limitF xs r c).Holds (Sum.elim z b) ↔ z ∈ closure (fibre c b) := by
  rw [limitF,everyF_iff [()] (by simp),Metric.mem_closure_iff]
  simp only [Formula.holds_imp,Formula.Holds,Expr.eval,Nat.cast_zero,Rat.cast_zero,Sum.elim_inl]
  have eq (t : Unit → ℝ) (ht : 0 < t ()) := closePointF_iff xs full c
    (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) (.inl ()) (Sum.elim t (Sum.elim z b)) ht
  constructor
  · intro h t ht
    exact (eq (fun _ => t) ht).mp (h _ ht)
  intro h t ht
  exact (eq t ht).mpr (h _ ht)

theorem hitsF_iff (r : β) (c d : Formula (α ⊕ β)) (b : β → ℝ) :
    (hitsF xs r c d).Holds b ↔ (fibre c b ∩ closure (fibre d b)).Nonempty := by
  rw [hitsF,someF_iff _ full]
  simp only [Formula.Holds,limitF_iff xs full]
  rfl

theorem edgeF_iff (r : β) (c d : Formula (α ⊕ β)) (b : β → ℝ) :
    (edgeF xs r c d).Holds b ↔ Cover.Contact (fibre c b) (fibre d b) := by
  rw [edgeF,Formula.Holds,hitsF_iff xs full,hitsF_iff xs full,Cover.Contact]

assert_kernel_only endpointF_iff
assert_kernel_only limitF_iff
assert_kernel_only hitsF_iff
assert_kernel_only edgeF_iff

end TetraStereo.Combinatorics.Universal.Cell
