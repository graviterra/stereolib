import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanMirror
import Mathlib.Algebra.BigOperators.Intervals

/-! # Mod-two cubical chains, supports and flat coordinates
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {J : Type*}

abbrev Ch (J : Type*) := Value J →+ ZMod 2

def boundary (C : Ch J) : Ch J where
  toFun w := C (bd w)
  map_add' f g := by rw [bd_add,map_add]
  map_zero' := by
    have h : bd (0 : Value J) = 0 := by funext S p; simp [bd]
    rw [h,map_zero]

@[simp] theorem boundary_apply (C : Ch J) (w : Value J) : boundary C w = C (bd w) := rfl

theorem sq_zero (C : Ch J) : boundary (boundary C) = 0 := by
  ext w
  have h : bd (bd w) = 0 := by funext S p; exact bd_bd w S p
  rw [boundary_apply,boundary_apply,h,map_zero]
  rfl

theorem boundary_add (C D : Ch J) : boundary (C + D) = boundary C + boundary D := rfl

def point (N : ℕ) : Ch J where
  toFun w := w ∅ (fun _ => N)
  map_add' _ _ := rfl
  map_zero' := rfl

theorem point_cycle (N : ℕ) : boundary (point (J := J) N) = 0 := by
  ext w
  change bd w ∅ (fun _ => N) = 0
  simp [bd]

def On (C : Ch J) (P : Finset J → Node J → Prop) : Prop :=
  ∀ u v, (∀ S p, P S p → u S p = v S p) → C u = C v

variable {C D : Ch J} {P Q : Finset J → Node J → Prop}

theorem On.add (c : On C P) (d : On D P) : On (C + D) P := by
  intro u v h
  simp only [AddMonoidHom.add_apply,c u v h,d u v h]

theorem On.and (c : On C P) (d : On C Q) :
    On C (fun S p => P S p ∧ Q S p) := by
  intro u v h
  let w : Value J := fun S p => if P S p then u S p else v S p
  refine (c u w (fun S p e => (if_pos e).symm)).trans (d w v ?_)
  intro S p e
  by_cases x : P S p
  · exact (if_pos x).trans (h S p ⟨x,e⟩)
  exact if_neg x

theorem On.toZero (c : On C P) (u : Value J) (h : ∀ S p, P S p → u S p = 0) :
    C u = 0 := (c u 0 h).trans (map_zero C)

def Flat (C : Ch J) (j : J) (N : ℕ) := On C (fun S p => j ∉ S ∧ p j = N)

variable {N : ℕ} {j : J}

theorem Flat.bd (h : Flat C j N) : Flat (boundary C) j N := by
  intro u v eq
  apply h
  intro S p k
  apply sum_congr rfl
  intro i m
  have d : j ≠ i := by rintro rfl; exact k.1 m
  have n : j ∉ S.erase i := fun t => k.1 (mem_of_mem_erase t)
  rw [eq _ _ ⟨n,k.2⟩,eq _ _ ⟨n,(up_other p d).trans k.2⟩]

assert_kernel_only sq_zero
assert_kernel_only Flat.bd
end
end TetraStereo.Clar.Six.Fan
