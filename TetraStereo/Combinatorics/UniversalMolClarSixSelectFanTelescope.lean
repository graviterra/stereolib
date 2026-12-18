import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanInterval

/-! # Boundary of a cubical cylinder by telescoping
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

open Function
variable {J : Type*} {j : J} {C : Ch J} {N a b : ℕ}

theorem telescope (h : a ≤ b) (f : ℕ → ZMod 2) :
    ∑ k ∈ Ico a b, (f k + f (k + 1)) = f a + f b := by
  induction b, h using Nat.le_induction with
  | base => simp [twice]
  | succ b h ih =>
    rw [sum_Ico_succ_top h,ih,←add_assoc,add_assoc (f a),twice,add_zero]

theorem stripe_bd_at (w : Value J) {S : Finset J} (m : j ∉ S) (p : Node J) (k : ℕ) :
    bd w (insert j S) (update p j k) =
      (w S (update p j k) + w S (update p j (k+1))) +
        bd (fun T q => w (insert j T) (update q j k)) S p := by
  rw [bd,sum_insert m,erase_insert m,increment]
  congr 1
  apply sum_congr rfl
  intro i h
  have t : j ≠ i := fun e => m (e.symm ▸ h)
  rw [erase_insert_of_ne t,up_update p t]

theorem Flat.stripe_bd (h : Flat C j N) (r : a ≤ b) :
    boundary (Fan.stripe j a b C) =
      (endPt j a C + endPt j b C) + Fan.stripe j a b (boundary C) := by
  ext w
  simp only [boundary_apply,AddMonoidHom.add_apply,endPt_apply,stripe_apply,← map_add]
  apply h
  intro S p m
  simp only [stripe_bd_at w m.1,Pi.add_apply]
  rw [sum_add_distrib,telescope r (fun k => w S (update p j k))]
  congr 1
  simp only [Parity.bd]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_add_distrib

assert_kernel_only Flat.stripe_bd
end
end TetraStereo.Clar.Six.Fan
