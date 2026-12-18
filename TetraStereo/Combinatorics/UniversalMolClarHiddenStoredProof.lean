import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredProtocol

/-! # Interleaved copy lower bounds survive arbitrary stopping and randomization -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {T V Z R : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z]
  {A B : T × V → Bool} {F G : T × V → Z → R} {y : T × V → Z} {pad : Z} {k : ℕ} (g : Game V Z R) {x w : Result}

theorem Game.ledger (h : Run T g.ok g.P pad k A F y x w) (f : parallel T g.ok F) :
    Ledger g.δ (free A) (g.history false pad A F y) (g.history true pad A F y)
      (g.account k pad A F y) x w := by
  induction h with
  | stop p lo hi =>
    exact stop_ledger lo hi g.lo g.hi (g.history_ge _ _ _ _ f) (g.history_ge _ _ _ _ f)
      (g.account_ge _ _ _ _ f) (g.account_top _ _ _ _ f)
  | random D p _ ih =>
    exact Stored.random p g.lo g.hi (g.history_ge _ _ _ _ f) (g.history_ge _ _ _ _ f)
      (g.account_ge _ _ _ _ f) (g.account_top _ _ _ _ f) (fun z => ih z f)
  | @step k A F y B G u a e X Y _ ih =>
    rw [balance u]
    exact Stored.combine _ g.lo g.hi (g.history_ge _ _ _ _ f) (g.history_ge _ _ _ _ f)
      (g.account_ge _ _ _ _ f) (g.account_top _ _ _ _ f)
      (g.history_step false pad y f u a e) (g.history_step true pad y f u a e)
      (g.account_step k pad y f u a e) (fun z hz => ih z (mem_filter.mp hz).2 a)

theorem Game.root (h : Test T g.ok g.P x w) :
    Ledger g.δ (Fintype.card T) 1 1 1 x w := by
  obtain ⟨pad,F,k,f,t⟩ := h
  have d := g.ledger t f
  rw [free_initial,g.history_start _ pad f,g.history_start _ pad f,g.account_start _ pad f] at d
  exact d

assert_kernel_only Game.ledger
assert_kernel_only Game.root

end Stored

end
end TetraStereo.Clar.Hidden
