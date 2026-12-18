import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredOutput

/-! # Applying the stored-copy theorem to adaptive Pauli experiments -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T] {Z : Type} [Fintype Z]
  {E : I → I → Prop} {n : ℕ} {r : Bool} {x y : Result} {v w : Bits I → ℂ}

/-- Arbitrary interleaving across the independent copies in T. The
statistics charge a copy once at its first measured site. -/
def Pool (T : Type*) [Fintype T] [DecidableEq T] (Z : Type) [Fintype Z]
    (r : Bool) (v w : Bits I → ℂ) :=
  Stored.Test T (PauliRows r) (fun b (F : Sites I → Z → Bra) => table F (if b then w else v))

def AdaptivePauli.game (h : AdaptivePauli E n v w) (r : Bool) (Z : Type) [Fintype Z] :
    Stored.Game (Sites I) Z Bra where
  ok := PauliRows r
  P b F := table F (if b then w else v)
  probability b F p := by
    cases b
    · exact table_dist p.1 h.first.2.2.1
    exact table_dist p.1 h.second.2.2.1
  stable _ := stable_table _ (fun _ f => f.1)
  δ := branchMass r n
  lo := (branchMass_pos r n).le
  hi := branchMass_le r n
  floor := by
    intro k H p
    have d := h.pauli_loss r H p
    rw [rootLoss_eq (path_dist p (fun _ f => f.1) h.first.2.2.1)
      (path_dist p (fun _ f => f.1) h.second.2.2.1)] at d
    change 1-branchMass r n ≤ Hidden.affinity (pathTable H v) (pathTable H w)
    linarith

theorem AdaptivePauli.pool_ledger (h : AdaptivePauli E n v w)
    (p : Pool T Z r v w x y) :
    Stored.Ledger (branchMass r n) (Fintype.card T) 1 1 1 x y :=
  (h.game r Z).root (T := T) p

theorem AdaptivePauli.pool_cost (h : AdaptivePauli E n v w)
    (p : Pool T Z r v w x y) (s : 2/3 ≤ success x y) :
    CoinCost r n (Fintype.card T) x y := by
  have e := h.pool_ledger p
  have a := e.prices s
  have g := e.common.limits s
  have m := (branchMass_pos r n).le
  have u := g.2.trans (mul_le_mul_of_nonneg_left
    (geom_le e.common.left.paid e.common.right.paid) m)
  exact ⟨a.1,a.2,g.2,u,u.trans (mul_le_mul_of_nonneg_left
    (by linarith [e.common.left.budget,e.common.right.budget]) m),g.1⟩

theorem AdaptivePauli.pool_scale (h : AdaptivePauli E n v w)
    (p : Pool T Z r v w x y) (s : 2/3 ≤ success x y) :
    lowerCost r * costScale r n ≤ x.copies ∧ lowerCost r * costScale r n ≤ y.copies ∧
      lowerCost r * costScale r n ≤ (Fintype.card T:ℝ) := by
  have d := (h.pool_ledger p).common
  have g := h.pool_cost p s
  have u := count_scale d.left.paid g.first
  exact ⟨u,count_scale d.right.paid g.second,u.trans d.left.budget⟩

assert_kernel_only AdaptivePauli.pool_ledger
assert_kernel_only AdaptivePauli.pool_cost
assert_kernel_only AdaptivePauli.pool_scale

end
end TetraStereo.Clar.Hidden
