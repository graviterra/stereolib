import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanChain

/-! # Capping and extending a chain in a fresh coordinate
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

open Function
variable {J : Type*} {i j : J} {C : Ch J} {N : ℕ}

def endPt (j : J) (k : ℕ) (C : Ch J) : Ch J where
  toFun w := C fun S p => w S (update p j k)
  map_zero' := map_zero C
  map_add' f g := map_add C (fun S p => f S (update p j k)) (fun S p => g S (update p j k))

def stripe (j : J) (a b : ℕ) (C : Ch J) : Ch J where
  toFun w := C fun S p => ∑ k ∈ Ico a b, w (insert j S) (update p j k)
  map_zero' := by simp; exact map_zero C
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext S p
    simp only [Pi.add_apply,sum_add_distrib]

@[simp] theorem endPt_apply (j : J) (k : ℕ) (C : Ch J) (w : Value J) :
    endPt j k C w = C fun S p => w S (update p j k) := rfl

@[simp] theorem stripe_apply (j : J) (a b : ℕ) (C : Ch J) (w : Value J) :
    stripe j a b C w = C fun S p => ∑ k ∈ Ico a b, w (insert j S) (update p j k) := rfl

theorem stripe_join (C : Ch J) (j : J) {a b d : ℕ} (h : a ≤ b) (k : b ≤ d) :
    stripe j a b C + stripe j b d C = stripe j a d C := by
  ext w
  rw [AddMonoidHom.add_apply,stripe_apply,stripe_apply,← map_add,stripe_apply]
  congr 1
  funext S p
  exact sum_Ico_consecutive _ h k

theorem stripe_zero (j : J) (a b : ℕ) : stripe j a b 0 = 0 := by
  ext w
  rfl

theorem Flat.center (h : Flat C j N) : endPt j N C = C := by
  ext w
  rw [endPt_apply]
  apply h
  intro S p t
  exact congrArg (w S) (by rw [← t.2,update_eq_self])

theorem Flat.stripe (h : Flat C j N) (a b : ℕ) (e : j ≠ i) :
    Flat (stripe i a b C) j N := by
  intro u v eq
  rw [stripe_apply,stripe_apply]
  apply h
  intro S p t
  exact sum_congr rfl fun _ _ => eq _ _ ⟨by simp [e,t.1],(update_of_ne e _ _).trans t.2⟩

theorem up_update (p : Node J) (h : j ≠ i) (k : ℕ) :
    up (update p j k) i = update (up p i) j k := by
  funext l
  by_cases t : l = j
  · subst l; simp [up,h]
  simp [up,t]

theorem increment (p : Node J) (j : J) (k : ℕ) :
    up (update p j k) j = update p j (k+1) := by
  funext l
  by_cases t : l = j
  · subst l; simp
  simp [up,t]

theorem Flat.endPt_bd (h : Flat C j N) (k : ℕ) :
    boundary (endPt j k C) = endPt j k (boundary C) := by
  ext w
  simp only [boundary_apply,endPt_apply]
  apply h
  intro S p t
  apply sum_congr rfl
  intro i m
  rw [up_update p (show j ≠ i from fun e => t.1 (e.symm ▸ m))]

assert_kernel_only Flat.endPt_bd
end
end TetraStereo.Clar.Six.Fan
