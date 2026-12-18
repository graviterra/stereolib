import Mathlib.Algebra.BigOperators.Pi
import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanPair

/-! # Cartesian products of cubical chains
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

open Sum
variable {J K : Type*}

def tensor (C : Ch J) (D : Ch K) : Ch (J ⊕ K) where
  toFun w := C fun S p => D fun T q => w (S.disjSum T) (Sum.elim p q)
  map_zero' := by
    have h : D (fun _ _ => 0) = 0 := map_zero D
    simp only [Pi.zero_apply,h]
    exact map_zero C
  map_add' u v := by
    rw [← map_add]
    congr 1
    funext S p
    rw [Pi.add_apply,Pi.add_apply,← map_add]
    rfl

theorem tensor_apply (C : Ch J) (D : Ch K) (w : Value (J ⊕ K)) :
    tensor C D w = C fun S p => D fun T q => w (S.disjSum T) (Sum.elim p q) := rfl

theorem tensor_add_left (C C' : Ch J) (D : Ch K) :
    tensor (C + C') D = tensor C D + tensor C' D := by ext w; rfl

theorem tensor_add_right (C : Ch J) (D D' : Ch K) :
    tensor C (D + D') = tensor C D + tensor C D' := by
  ext w
  simp only [tensor_apply,AddMonoidHom.add_apply,←map_add]
  rfl

theorem tensor_zero_left (D : Ch K) : tensor (0 : Ch J) D = 0 := by ext w; rfl

theorem tensor_zero_right (C : Ch J) : tensor C (0 : Ch K) = 0 := by
  ext w
  exact map_zero C

variable (S : Finset J) (T : Finset K) (p : Node J) (q : Node K)

theorem erase_left (i : J) :
    @Finset.erase _ (Classical.typeDecidableEq _) (S.disjSum T) (inl i) = (S.erase i).disjSum T := by
  ext x
  cases x <;> simp

theorem erase_right (i : K) :
    @Finset.erase _ (Classical.typeDecidableEq _) (S.disjSum T) (inr i) = S.disjSum (T.erase i) := by
  ext x
  cases x <;> simp

theorem up_left (i : J) : up (Sum.elim p q) (inl i) = Sum.elim (up p i) q := by
  funext x
  cases x <;> simp [up]

theorem up_right (i : K) : up (Sum.elim p q) (inr i) = Sum.elim p (up q i) := by
  funext x
  cases x <;> simp [up]

theorem tensor_bd (C : Ch J) (D : Ch K) :
    boundary (tensor C D) = tensor (boundary C) D + tensor C (boundary D) := by
  ext w
  simp only [boundary_apply,tensor_apply,AddMonoidHom.add_apply,← map_add]
  congr 1
  funext S p
  simp only [bd,Pi.add_apply,sum_disjSum,erase_left,erase_right,up_left,up_right,
    ← map_add,← map_sum]
  congr 1
  funext T q
  simp only [Pi.add_apply,sum_apply,bd]

assert_kernel_only tensor_bd
end
end TetraStereo.Clar.Six.Fan
