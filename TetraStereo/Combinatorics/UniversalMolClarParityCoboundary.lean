import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import TetraStereo.KernelOnly

/-! # Cubical coboundaries modulo two

A face of the grid is determined by a lower vertex and a finite
set of free directions. Each direction gives two facets, and each
codimension-two face occurs twice in the iterated boundary.
-/
namespace TetraStereo.Clar.Parity
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*}

abbrev Node (ι : Type*) := ι → ℕ
abbrev Value (ι : Type*) := Finset ι → Node ι → ZMod 2

def up (p : Node ι) (i : ι) : Node ι := fun j => if j = i then p j + 1 else p j

@[simp] theorem up_same (p : Node ι) (i : ι) : up p i i = p i + 1 := by simp [up]
theorem up_other (p : Node ι) {i j : ι} (h : j ≠ i) : up p i j = p j := if_neg h
theorem up_comm (p : Node ι) (i j) : up (up p i) j = up (up p j) i := by
  funext k
  simp only [up]
  split_ifs <;> rfl

theorem twice (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

theorem paired (g : ι → ι → ZMod 2) (h : ∀ i j, g i j = g j i) (S : Finset ι) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, g i j = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S m ih =>
    rw [sum_insert m,erase_insert m]
    have eq (j) (k : j ∈ S) :
        (∑ l ∈ (insert i S).erase j, g j l) = g i j + ∑ l ∈ S.erase j, g j l := by
      have ne : i ≠ j := fun e => m (e.symm ▸ k)
      rw [erase_insert_of_ne ne,sum_insert (fun t => m (mem_of_mem_erase t)),h i j]
    rw [sum_congr rfl eq,sum_add_distrib,ih,add_zero,twice]

def bd (w : Value ι) : Value ι :=
  fun S p => ∑ i ∈ S, (w (S.erase i) p + w (S.erase i) (up p i))

theorem bd_bd (w : Value ι) (S : Finset ι) (p : Node ι) : bd (bd w) S p = 0 := by
  let g (i j) := w ((S.erase i).erase j) p + w ((S.erase i).erase j) (up p j) +
    (w ((S.erase i).erase j) (up p i) + w ((S.erase i).erase j) (up (up p i) j))
  have sym (i j) : g i j = g j i := by
    unfold g
    rw [erase_right_comm,up_comm]
    exact add_add_add_comm ..
  rw [← paired g sym S]
  apply sum_congr rfl
  intro i _
  rw [bd,bd,← sum_add_distrib]

assert_kernel_only bd_bd
end
end TetraStereo.Clar.Parity
