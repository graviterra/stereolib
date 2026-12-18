import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredGlobal

/-! # Conservation and the exact penalty for newly touched copies -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {T V Z R : Type*} [Fintype T] [Fintype V] [DecidableEq V] [Fintype Z] (g : Game V Z R)
  {A B : T × V → Bool} {F G : T × V → Z → R} {y : T × V → Z} {pad : Z} {k : ℕ}

theorem Game.history_start (b : Bool) (pad : Z) (f : parallel T g.ok F) :
    g.history b pad (fun _ => false) F (fun _ => pad) = 1 := by
  refine prod_eq_one fun i _ => ?_
  change g.mass b pad (fun _ => false) (lane F i) (fun _ => pad) = 1
  rw [g.empty_mass _ _ _ (f i),if_pos rfl]

theorem Game.account_start (k : ℕ) (pad : Z) (f : parallel T g.ok F) :
    g.account k pad (fun _ => false) F (fun _ => pad) = 1 := by
  refine prod_eq_one fun i _ => ?_
  change g.reserve k pad (fun _ => false) (lane F i) (fun _ => pad) = 1
  rw [reserve,if_pos rfl,g.empty_mass _ _ _ (f i),if_pos rfl]

variable [DecidableEq T]

theorem Game.history_step (b : Bool) (pad : Z) (y : T × V → Z)
    (f : parallel T g.ok F) (u : Extends A B) (a : parallel T g.ok G)
    (e : ∀ i, A i = true → G i = F i) :
    (∑ z ∈ Batch.segment pad A y, g.history b pad B G z) = g.history b pad A F y := by
  unfold history
  rw [product_segment pad A y (fun i => g.mass b pad (lane B i) (lane G i))]
  exact prod_congr rfl fun i _ => g.step _ _ _ (f i)
    (fun j => u (i,j)) (a i) (fun j => e (i,j))

theorem Game.account_step (k : ℕ) (pad : Z) (y : T × V → Z)
    (f : parallel T g.ok F) (u : Extends A B) (a : parallel T g.ok G)
    (e : ∀ i, A i = true → G i = F i) :
    (1-g.δ)^touched A B * g.account (k+1) pad A F y ≤
      ∑ z ∈ Batch.segment pad A y, g.account k pad B G z := by
  unfold account touched
  rw [product_segment pad A y (fun i => g.reserve k pad (lane B i) (lane G i)),
    ←prod_pow_eq_pow_sum,←prod_mul_distrib]
  exact prod_le_prod
    (fun i _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr g.hi) _) (g.reserve_ge _ _ _ _ (f i)))
    (fun i _ => g.reserve_step _ _ _ (f i) (fun j => u (i,j)) (a i) (fun j => e (i,j)))

assert_kernel_only Game.history_start
assert_kernel_only Game.account_start
assert_kernel_only Game.history_step
assert_kernel_only Game.account_step

end Stored

end
end TetraStereo.Clar.Hidden
