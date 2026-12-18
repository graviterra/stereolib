import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredReserve

/-! # Global history masses, remaining copies and continuation discounts -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {T V Z R : Type*} [Fintype T] [Fintype V] [DecidableEq V] [Fintype Z] (g : Game V Z R)
  {A B : T × V → Bool} {F G : T × V → Z → R} {y : T × V → Z} {pad : Z} {k : ℕ}

def free (A : T × V → Bool) := ∑ i, fresh (lane A i)
def touched (A B : T × V → Bool) := ∑ i, charge (lane A i) (lane B i)

omit [DecidableEq V] in
theorem balance (u : Extends A B) : free A = touched A B + free B := by
  rw [free,touched,free,←sum_add_distrib]
  exact sum_congr rfl fun i _ => fresh_balance (fun j => u (i,j))

omit [DecidableEq V] in
theorem free_initial : free (fun _ : T × V => false) = Fintype.card T := by
  have h (i : T) : lane (fun _ : T × V => false) i = fun _ => false := rfl
  simp [free,fresh,h]

def Game.history (b : Bool) (pad : Z) (A : T × V → Bool) (F : T × V → Z → R)
    (y : T × V → Z) := ∏ i, g.mass b pad (lane A i) (lane F i) (lane y i)

def Game.account (k : ℕ) (pad : Z) (A : T × V → Bool) (F : T × V → Z → R)
    (y : T × V → Z) := ∏ i, g.reserve k pad (lane A i) (lane F i) (lane y i)

theorem Game.history_ge (b : Bool) (pad : Z) (A : T × V → Bool) (y : T × V → Z)
    (f : parallel T g.ok F) : 0 ≤ g.history b pad A F y :=
  prod_nonneg fun i _ => g.mass_ge _ _ _ _ (f i)

theorem Game.account_ge (k : ℕ) (pad : Z) (A : T × V → Bool) (y : T × V → Z)
    (f : parallel T g.ok F) : 0 ≤ g.account k pad A F y :=
  prod_nonneg fun i _ => g.reserve_ge _ _ _ _ (f i)

theorem Game.account_top (k : ℕ) (pad : Z) (A : T × V → Bool) (y : T × V → Z)
    (f : parallel T g.ok F) :
    g.account k pad A F y ≤ geom (g.history false pad A F y) (g.history true pad A F y) := by
  unfold history geom
  rw [Real.sqrt_prod _ (fun i _ => g.mass_ge _ _ _ _ (f i)),
    Real.sqrt_prod _ (fun i _ => g.mass_ge _ _ _ _ (f i)),←prod_mul_distrib]
  exact prod_le_prod (fun i _ => g.reserve_ge _ _ _ _ (f i))
    (fun i _ => g.reserve_upper _ _ _ _ (f i))

assert_kernel_only balance
assert_kernel_only free_initial
assert_kernel_only Game.account_top

end Stored

end
end TetraStereo.Clar.Hidden
