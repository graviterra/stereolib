import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredGame

/-! # A continuation affinity defined without postulating an optimal strategy -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {V Z R : Type*} [Fintype V] [DecidableEq V] [Fintype Z] (g : Game V Z R)
  {A B : V → Bool} {F G : V → Z → R} {y : V → Z} {pad : Z} {k : ℕ}

def Game.pay (F : V → Z → R) (z : V → Z) := geom (g.P false F z) (g.P true F z)

def Game.values (k : ℕ) (pad : Z) (A : V → Bool) (F : V → Z → R) (y : V → Z) : Set ℝ :=
  {u | ∃ H, Node pad g.ok H (k+1) A y F ∧ subtotal pad A y g.pay H = u}

def Game.future (k : ℕ) (pad : Z) (A : V → Bool) (F : V → Z → R) (y : V → Z) :=
  sInf (g.values k pad A F y)

theorem Game.possible (k : ℕ) (pad : Z) (A : V → Bool) (y : V → Z) (f : g.ok F) :
    (g.values k pad A F y).Nonempty :=
  ⟨_,_,Node.fill (k+1) _ _ f (by simp),rfl⟩

theorem Game.lower_values (k : ℕ) (pad : Z) (A : V → Bool) (F : V → Z → R) (y : V → Z) :
    0 ∈ lowerBounds (g.values k pad A F y) := by
  rintro _ ⟨H,_,rfl⟩
  exact sum_nonneg fun _ _ => geom_ge _ _

theorem Game.future_ge (k : ℕ) (pad : Z) (A : V → Bool) (y : V → Z) (f : g.ok F) :
    0 ≤ g.future k pad A F y :=
  le_csInf (g.possible _ _ _ _ f) (g.lower_values _ _ _ _ _)

theorem Game.future_le {H : (V → Z) → V → Z → R}
    (h : Node pad g.ok H (k+1) A y F) :
    g.future k pad A F y ≤ subtotal pad A y g.pay H :=
  csInf_le ⟨_,g.lower_values _ _ _ _ _⟩ ⟨H,h,rfl⟩

theorem Game.future_step (k : ℕ) (pad : Z) (y : V → Z) (u : Extends A B)
    (a : g.ok G) (e : ∀ i, A i = true → G i = F i) :
    g.future (k+1) pad A F y ≤ ∑ z ∈ Batch.segment pad A y, g.future k pad B G z := by
  refine choose_infimum _ (g.values k pad B G) (fun _ => g.possible _ _ _ _ a)
    (fun v hv => ?_)
  change ∀ z, ∃ H, Node pad g.ok H (k+1) B z G ∧ subtotal pad B z g.pay H = v z at hv
  choose H p s using hv
  apply le_trans (g.future_le (y := y) (Node.paste u a e (by simp) p))
  rw [subtotal_step u]
  exact le_of_eq (sum_congr rfl fun z _ => s z)

assert_kernel_only Game.future_ge
assert_kernel_only Game.future_step

end Stored

end
end TetraStereo.Clar.Hidden
