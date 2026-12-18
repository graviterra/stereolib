import TetraStereo.Combinatorics.UniversalMolClarPackedCard

/-! # A decoder-free test for triangular row rank

Every set bit in the union of the lowest set bits gives a pivot.
Several columns can supply the same pivot. No assignment of all
columns to pivots is needed.
-/
namespace TetraStereo.Clar.Packed
open Matching Columns Finset
open scoped Classical
section

def firstBit (x : ℕ) := x &&& (x ^^^ (x - 1))

theorem first_spec {x i : ℕ} (h : (firstBit x).testBit i = true) :
    x.testBit i = true ∧ ∀ j < i, x.testBit j = false := by
  rw [firstBit,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true] at h
  have k : (x-1).testBit i = false := by
    cases t : (x-1).testBit i <;> simp_all
  refine ⟨h.1,?_⟩
  have a := h.1
  clear h
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Nat.testBit_succ] at a k
    have even : x % 2 = 0 := by
      by_contra bad
      rw [show (x-1)/2 = x/2 by omega,a] at k
      contradiction
    rw [show (x-1)/2 = x/2 - 1 by omega] at k
    intro j lt
    cases j with
    | zero => simp [Nat.testBit_eq_decide_div_mod_eq,even]
    | succ j => rw [Nat.testBit_succ]; exact ih k a j (Nat.lt_of_succ_lt_succ lt)

def leaders (A B : List ℕ) := unionMask (fun a => unionMask (fun b => firstBit (a &&& b)) B) A

theorem join_leaders {A B D : List ℕ} {u v : ℕ} (h : leaders A D = u)
    (k : leaders B D = v) : leaders (A ++ B) D = u ||| v := by
  rw [←h,←k,leaders,union_append]
  rfl

variable {n : ℕ} {g : Patch (Fin n)} {w : Tests n}

def masks (g : Patch (Fin n)) (w : Tests n) := (Search.all g).map (mask w)

def Stair {I : Type*} (E : I → I → Prop) (m : ℕ) (z : ℕ → Bits I) :=
  ∀ k < m, ∃ d : Double E, compatible d (z k) ∧ ∀ j < k, ¬ compatible d (z j)

assert_kernel_only first_spec
end
end TetraStereo.Clar.Packed
