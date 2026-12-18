import TetraStereo.Combinatorics.UniversalMolClarPhysicalGraph50
import TetraStereo.Combinatorics.UniversalMolClarPhysicalMenu50

/-! # Optimal probability menus for every successful pair

The same 90,046 computational probabilities are retained in
every menu. For any of the 56 unordered pairs add 39 probabilities
from its X/X setting, with arbitrary X signs on each individual
row. These 90,085 readings suffice on the full matching span.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Product Patch50
open scoped Classical
noncomputable section

def baseline (k : Fin 90046) := menu50 (.inl k)

def readings (i j : Site) (p : ℕ) (a b : Test → Bool) (k : Test) :=
  effect (setting (xmask i j) (put i j (labels i j p k) (a k) (b k)))

def menu (i j : Site) (p : ℕ) (a b : Test → Bool) : Tickets → Obs (Bits Idx) :=
  Sum.elim baseline (readings i j p a b)

variable {i j : Site} {r s : ℕ} {A : Ens (Bits Idx) r} {B : Ens (Bits Idx) s}

theorem recover_z (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1)
    (e : ∀ k, read A (baseline k) = read B (baseline k)) : SameZ A B := by
  apply same_z.mpr
  apply census.short (represented ha ma) (represented hb mb)
  intro k
  have f := event A (ticket (.inl k))
  have g := event B (ticket (.inl k))
  have m := Complex.ofReal_injective (f.symm.trans ((e k).trans g))
  exact congrArg Complex.re ((Stripe.positive_iff (represented ha ma) (represented hb mb)
    (ticket (.inl k)) rfl).mp m)

theorem menus (h : i ≠ j) (ok : SufficientPair G.edge i j) :
    ∃ p, ∀ a b : Test → Bool,
      Supplement G.edge (readings i j p a b) ∧ Complete G.edge (menu i j p a b) := by
  obtain ⟨p,d⟩ := triangular h ok
  refine ⟨p,fun a b => ⟨signed d h a b,?_⟩⟩
  intro r s A B ha ma hb mb e
  exact signed d h a b r s A B ha ma hb mb
    (recover_z ha ma hb mb (fun k => e (.inl k))) (fun k => e (.inr k))

theorem optimal (h : i ≠ j) (ok : SufficientPair G.edge i j) :
    IsLeast {n : ℕ | ∃ z : Fin n → Bits Idx,
      Supplement G.edge (fun k => effect (setting (xmask i j) (z k)))} 39 := by
  constructor
  · obtain ⟨p,d⟩ := menus h ok
    exact ⟨_,(d (fun _ => false) (fun _ => false)).1⟩
  rintro n ⟨z,t⟩
  rw [←Fintype.card_fin n]
  apply needed50 (fun _ => univ) (fun _ => xmask i j) z
  intro r s A B ha ma hb mb e k
  exact t _ _ _ _ ha ma hb mb e (fun l =>
    by simpa only [marginal,mem_univ,if_true,setting,effect_tens] using k l)

assert_kernel_only recover_z
assert_kernel_only menus
assert_kernel_only optimal
end
end TetraStereo.Clar.Physical.Tile
