import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TetraStereo.KernelOnly

/-! # Binary checks with path and chord readings

A path is represented by its set of sites. Its bit is the sum of their
half-differences modulo two. The available chords have path bit zero.
The sign-sum hypothesis in the final equivalence is simultaneous across
all rows. It is separate from the deterministic parity calculation.
-/

namespace TetraStereo.Combinatorics.ContactChord

open Finset
open scoped Classical
noncomputable section

variable {I E R : Type*} [Fintype I] [Fintype E]

def bit (x : ZMod 2) : ℤ := if x = 0 then 0 else 1

private theorem cast_bit : ∀ x : ZMod 2, (bit x : ZMod 2) = x := by decide

private theorem twice : ∀ x : ZMod 2, x+x = 0 := by decide

def path (P : E → Finset I) (D : I → ℤ) (e : E) := ∑ i ∈ P e, (D i : ZMod 2)

def available (P : E → Finset I) (D : I → ℤ) := univ.filter fun e => path P D e = 0

def check (H : I → ZMod 2) (D : I → ℤ) := ∑ i, H i * D i

def column (P : E → Finset I) (H : I → ZMod 2) (v : E → ℤ) (i : I) :=
  bit (H i + ∑ e, if i ∈ P e then (v e : ZMod 2) else 0)

def anchor (v : E → ℤ) := bit (∑ e, (v e : ZMod 2))

def target (P : E → Finset I) (H : I → ZMod 2) (v : E → ℤ) (D : I → ℤ) :=
  -((∑ i, column P H v i * D i) + anchor v)

variable (P : E → Finset I) (H : I → ZMod 2) (v : E → ℤ) (D : I → ℤ)

omit [Fintype I] [Fintype E] in
/-- An exact integer path equation determines the chord bit. -/
theorem path_bit {e : E} {d : ℤ} (eq : d = ∑ i ∈ P e, D i) :
    (d : ZMod 2) = path P D e := by rw [eq,Int.cast_sum]; rfl

omit [Fintype I] in
/-- For a chord half-difference in the allowed range, its half-sum
is adjustable precisely on the zero-bit paths. -/
theorem available_iff {e : E} {d : ℤ} (eq : d = ∑ i ∈ P e, D i) (bound : |d| ≤ 1) :
    e ∈ available P D ↔ d = 0 := by
  simp only [available,mem_filter,mem_univ,true_and,← path_bit P D eq]
  have h := abs_le.mp bound
  rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl | rfl | rfl <;> decide

private theorem weighted :
    ((∑ i, column P H v i * D i : ℤ) : ZMod 2) =
      check H D + ∑ e, (v e : ZMod 2) * path P D e := by
  simp only [Int.cast_sum,Int.cast_mul,column,cast_bit,add_mul,sum_add_distrib,check]
  congr 1
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,path,mul_sum]
  simp

/-- The parity discrepancy of the target from the available column
sum is exactly the original binary check. -/
theorem target_parity :
    (target P H v D : ZMod 2) = check H D + ∑ e ∈ available P D, (v e : ZMod 2) := by
  have neg : ∀ x : ZMod 2, -x = x := by decide
  rw [target,Int.cast_neg,neg,Int.cast_add,weighted,anchor,cast_bit,add_assoc,← sum_add_distrib]
  rw [available,sum_filter]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  exact (show ∀ x y : ZMod 2, x*y+x = if y = 0 then x else 0 by decide) _ _

/-- The integer target is in the box required by the signed sum lemma. -/
theorem target_bound (bounded : ∀ i, |D i| ≤ 1) :
    |target P H v D| ≤ (Fintype.card I : ℤ) + 1 := by
  have each (i) (_ : i ∈ univ) : |column P H v i * D i| ≤ 1 := by
    unfold column bit
    split <;> simp [bounded]
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum each)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [target,abs_neg]
  apply (abs_add_le _ _).trans
  refine add_le_add h ?_
  unfold anchor bit
  split <;> decide

def Sign (s : ℤ) : Prop := s = 1 ∨ s = -1

private theorem sign_bit {s : ℤ} (hs : Sign s) : (s : ZMod 2) = 1 := by
  rcases hs with rfl | rfl <;> decide

/-- Chord half-sums vanish off the available set. On it they are the
chosen signs. Reduction of G6 works for either sign of the anchor. -/
theorem reduction {g : ℤ} {s : E → ℤ} (hg : Sign g)
    (hs : ∀ e ∈ available P D, Sign (s e)) :
    (((∑ i, column P H v i * D i) + anchor v * g +
      ∑ e ∈ available P D, v e * s e : ℤ) : ZMod 2) = check H D := by
  have chord : ((∑ e ∈ available P D, v e * s e : ℤ) : ZMod 2) =
      ∑ e ∈ available P D, (v e : ZMod 2) := by
    rw [Int.cast_sum]
    exact sum_congr rfl fun e he => by rw [Int.cast_mul,sign_bit (hs e he),mul_one]
  have neg : ∀ x : ZMod 2, -x = x := by decide
  rw [Int.cast_add,chord,Int.cast_add,Int.cast_mul,sign_bit hg,mul_one,← Int.cast_add,
    ← neg (((∑ i, column P H v i * D i) + anchor v : ℤ) : ZMod 2),← Int.cast_neg]
  rw [← target,target_parity,add_assoc,twice,add_zero]

/-- Exact G6 solvability with anchor one is equivalent to all checks
passing, provided the available columns realize every matching target. -/
theorem system_iff (H : R → I → ZMod 2) (v : R → E → ℤ) (bounded : ∀ i, |D i| ≤ 1)
    (supply : ∀ t : R → ℤ, (∀ r, |t r| ≤ (Fintype.card I : ℤ) + 1) →
      (∀ r, (t r : ZMod 2) = ∑ e ∈ available P D, (v r e : ZMod 2)) →
      ∃ s : E → ℤ, (∀ e ∈ available P D, Sign (s e)) ∧
        ∀ r, ∑ e ∈ available P D, v r e * s e = t r) :
    (∃ s : E → ℤ, (∀ e ∈ available P D, Sign (s e)) ∧
      ∀ r, (∑ i, column P (H r) (v r) i * D i) + anchor (v r) +
        ∑ e ∈ available P D, v r e * s e = 0) ↔ ∀ r, check (H r) D = 0 := by
  constructor
  · rintro ⟨s,hs,eq⟩ r
    rw [← reduction P (H r) (v r) D (Or.inl rfl : Sign 1) hs,mul_one,eq,Int.cast_zero]
  · intro ok
    obtain ⟨s,hs,eq⟩ := supply (fun r => target P (H r) (v r) D)
      (fun r => target_bound P (H r) (v r) D bounded)
      (fun r => by rw [target_parity,ok,zero_add])
    exact ⟨s,hs,fun r => by rw [eq,target,add_neg_cancel]⟩

assert_kernel_only TetraStereo.Combinatorics.ContactChord.path_bit
assert_kernel_only TetraStereo.Combinatorics.ContactChord.available_iff
assert_kernel_only TetraStereo.Combinatorics.ContactChord.target_parity
assert_kernel_only TetraStereo.Combinatorics.ContactChord.target_bound
assert_kernel_only TetraStereo.Combinatorics.ContactChord.reduction
assert_kernel_only TetraStereo.Combinatorics.ContactChord.system_iff

end
end TetraStereo.Combinatorics.ContactChord
