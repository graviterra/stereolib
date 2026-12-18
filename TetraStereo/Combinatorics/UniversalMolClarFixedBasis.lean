import TetraStereo.Combinatorics.UniversalMolClarTwoRight

/-! # A single product basis, with all X outcomes fixed -/
namespace TetraStereo.Clar.Packed
open Matching Columns Finset MvPolynomial Stripe
open scoped Classical
noncomputable section

def Triangular {I : Type*} [Fintype I] (E : I → I → Prop) (m : ℕ)
    (y : ℕ → Sites I → ℂ) :=
  ∀ i < m, ∃ d : Double E, eval (y i) (column d) ≠ 0 ∧ ∀ j < i, eval (y j) (column d) = 0

variable {n : ℕ} {g : Patch (Fin (n+1))} {w : Tests (n+1)} {H : Holes (n+1)}
  {a b : ℕ} {u v : List Record} {k : ℕ}

def matched (w : Tests (n+1)) (H : Holes (n+1)) (k : ℕ) (A : List Record) :=
  A.map fun p => bitmap w H (row n k p)

def Tested (g : Patch (Fin (n+1))) (w : Tests (n+1)) (H : Holes (n+1)) (a : ℕ) :=
  ∀ i < w.width, a.testBit i = true → ∃ d : Double g.edge,
    eval (mixed w H i) (column d) ≠ 0 ∧ ∀ j < i, eval (mixed w H j) (column d) = 0

theorem Tested.join (ha : Tested g w H a) (hb : Tested g w H b) :
    Tested g w H (a ||| b) := by
  intro i hi h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha i hi) (hb i hi)

theorem Tested.done (ha : Tested g w H a) (full : a = 2^w.width-1) :
    Triangular g.edge w.width (mixed w H) := by
  intro i h
  apply ha i h
  rw [full,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem Tested.batch (hu : u.all (legal g k) = true) (hv : v.all (legal g k) = true)
    (h : leaders (matched w H k u) (matched w H k v) = a) : Tested g w H a := by
  intro i hi e
  rw [←h] at e
  simp only [leaders,union_spec,matched,List.mem_map] at e
  obtain ⟨_,⟨A,hA,rfl⟩,_,⟨B,hB,rfl⟩,o⟩ := e
  obtain ⟨P,p⟩ := valid (List.all_eq_true.mp hu _ hA)
  obtain ⟨Q,q⟩ := valid (List.all_eq_true.mp hv _ hB)
  obtain ⟨yes,no⟩ := first_spec (x := live w H k A B) o
  refine ⟨duo P Q,?_,fun j hj => ?_⟩
  · rw [test_pair p q H hi,if_pos yes];simp
  rw [test_pair p q H (hj.trans hi),if_neg (by simp [no _ hj])]

assert_kernel_only Tested.batch
assert_kernel_only Tested.done
end
end TetraStereo.Clar.Packed
