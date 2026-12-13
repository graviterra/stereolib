import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # A ten-coordinate map separating ternary and integer parity

Every ternary point in the real image has even sum. Nevertheless the
image contains an integer point of sum five. The obstruction is proved
by eliminating the parameters in five identities on the output pairs.
-/

namespace TetraStereo.Combinatorics.ContactTurnParity

def T {R : Type*} [AddCommGroup R] (a b c d e : R) : Fin 10 → R :=
  ![a+b, a-b, c+d+e+b, c+d+e-b, -a-c+e+b, -a-c+e-b,
    a-d+e+b, a-d+e-b, e+(a-c+d), e-(a-c+d)]

theorem coordinate_sum {R : Type*} [CommRing R] (a b c d e : R) :
    ∑ i, T a b c d e i = 2*a + 8*e := by
  simp [T,Fin.sum_univ_succ]
  ring

def unit (j i : Fin 5) : ℤ := if j = i then 1 else 0

def column (j : Fin 5) := T (unit j 0) (unit j 1) (unit j 2) (unit j 3) (unit j 4)

def Ternary (y : Fin 10 → ℤ) : Prop := ∀ i, -1 ≤ y i ∧ y i ≤ 1

theorem columns : ∀ j, Ternary (column j) := by
  unfold Ternary
  decide +kernel

/-- The half-input gives an integral vector outside the ternary box. -/
def witness : Fin 10 → ℤ := ![1,0,2,1,0,-1,1,0,1,0]

theorem half_input :
    T (1/2 : ℝ) (1/2) (1/2) (1/2) (1/2) = fun i => (witness i : ℝ) := by
  funext i
  fin_cases i <;> norm_num [T,witness]

theorem witness_sum : ∑ i, witness i = 5 := by
  norm_num [witness,Fin.sum_univ_succ]

/-- Three equal differences, the sum of the middle three pairs and
the difference of the last pair are independent of the choice of lift. -/
def Relations (y : Fin 10 → ℤ) : Prop :=
  y 2 - y 3 = y 0 - y 1 ∧
  y 4 - y 5 = y 0 - y 1 ∧
  y 6 - y 7 = y 0 - y 1 ∧
  y 2 + y 3 + y 4 + y 5 + y 6 + y 7 = 3 * (y 8 + y 9) ∧
  y 8 - y 9 = 3 * (y 0 + y 1) + y 4 + y 5 - y 6 - y 7

theorem relations {a b c d e : ℝ} {y : Fin 10 → ℤ}
    (eq : T a b c d e = fun i => (y i : ℝ)) : Relations y := by
  have h (i) : (y i : ℝ) = T a b c d e i := (congrFun eq i).symm
  unfold Relations
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply Int.cast_injective (α := ℝ) <;>
    push_cast <;> simp only [h] <;> simp [T] <;> ring

/-- An odd first pair sum would give three middle pair sums of
magnitude one. They must agree, forcing a last difference of magnitude
three, impossible for two ternary entries. -/
theorem first_even {y : Fin 10 → ℤ} (hy : Ternary y) (rel : Relations y) :
    (y 0 + y 1) % 2 = 0 := by
  obtain ⟨u,v,w,mid,last⟩ := rel
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  have h4 := hy 4
  have h5 := hy 5
  have h6 := hy 6
  have h7 := hy 7
  have h8 := hy 8
  have h9 := hy 9
  by_contra odd
  have a : y 2 + y 3 = 1 ∨ y 2 + y 3 = -1 := by omega
  have b : y 4 + y 5 = 1 ∨ y 4 + y 5 = -1 := by omega
  have c : y 6 + y 7 = 1 ∨ y 6 + y 7 = -1 := by omega
  have same : y 4 + y 5 = y 6 + y 7 := by omega
  omega

theorem ternary_even {a b c d e : ℝ} {y : Fin 10 → ℤ}
    (eq : T a b c d e = fun i => (y i : ℝ)) (hy : Ternary y) :
    (∑ i, y i) % 2 = 0 := by
  have rel := relations eq
  have even := first_even hy rel
  obtain ⟨_,_,_,mid,_⟩ := rel
  simp [Fin.sum_univ_succ]
  omega

section Pairs

open Finset

variable {I : Type*} {s t : I → ℤ}

def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

def half (s t : I → ℤ) (i : I) := (s i + t i) / 2

theorem half_range (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i)) (i : I) :
    -1 ≤ half s t i ∧ half s t i ≤ 1 ∧ 2 * half s t i = s i + t i := by
  have a := hs i
  have b := ht i
  unfold Sign at a b
  unfold half
  omega

/-- The product is independent of the pairing. Its correction to
the opposite-sign baseline counts equal pairs modulo two. -/
theorem pair_product (S : Finset I) (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i)) :
    ∏ i ∈ S, (s i * t i) =
      (-1 : ℤ)^S.card * (if (∑ i ∈ S, half s t i) % 2 = 0 then 1 else -1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,pow_succ,ih]
    unfold half
    rcases hs i with a | a <;> rcases ht i with b | b <;>
      rw [a,b] <;> split_ifs <;> simp <;> omega

theorem even_product (S : Finset I) (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i))
    (even : (∑ i ∈ S, half s t i) % 2 = 0) :
    ∏ i ∈ S, (s i * t i) = (-1 : ℤ)^S.card := by
  rw [pair_product S hs ht,if_pos even,mul_one]

/-- Each of the five doubled columns is realized by two independent
signs at each of the ten vertices. -/
theorem column_lift (j : Fin 5) :
    ∃ s t : Fin 10 → ℤ, (∀ i, Sign (s i)) ∧ (∀ i, Sign (t i)) ∧
      ∀ i, s i + t i = 2 * column j i := by
  refine ⟨fun i => if column j i < 0 then -1 else 1,
    fun i => if column j i > 0 then 1 else -1,?_,?_,?_⟩
  · intro i
    dsimp only [Sign]
    split <;> simp
  · intro i
    dsimp only [Sign]
    split <;> simp
  · intro i
    have := columns j i
    dsimp only
    split_ifs <;> omega

/-- If the ten unhalved vertex sums lie in the real image, the
product of the twenty signs is positive. -/
theorem turn_product {s t : Fin 10 → ℤ} (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i))
    {a b c d e : ℝ} (eq : T a b c d e = fun i => (s i : ℝ) + t i) :
    ∏ i, (s i * t i) = 1 := by
  have scaled : T (a/2) (b/2) (c/2) (d/2) (e/2) = fun i => T a b c d e i / 2 := by
    funext i
    fin_cases i <;> simp [T] <;> ring
  have mid : T (a/2) (b/2) (c/2) (d/2) (e/2) = fun i => (half s t i : ℝ) := by
    rw [scaled,eq]
    funext i
    have h : (2 : ℝ) * half s t i = (s i : ℝ) + t i := by
      exact_mod_cast (half_range hs ht i).2.2
    change ((s i : ℝ) + t i) / 2 = _
    rw [← h]
    ring
  have hy : Ternary (half s t) := fun i =>
    ⟨(half_range hs ht i).1,(half_range hs ht i).2.1⟩
  rw [even_product univ hs ht (ternary_even mid hy)]
  simp

end Pairs

assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.coordinate_sum
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.columns
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.half_input
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.witness_sum
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.relations
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.first_even
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.ternary_even
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.half_range
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.pair_product
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.even_product
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.column_lift
assert_kernel_only TetraStereo.Combinatorics.ContactTurnParity.turn_product

end TetraStereo.Combinatorics.ContactTurnParity
