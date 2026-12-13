import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import TetraStereo.KernelOnly

/-! # Synchronizing two signed readings

A single arm enforces a product constraint on four signs. Two oppositely
directed arms synchronize the local products and route their inputs either
straight through or in reverse order. For general integer solutions we
retain a parity constraint and an exact sum identity. The final section
computes the parity of signed indicator half-sums.
-/

namespace TetraStereo.Combinatorics.ContactSynchronize

def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

variable {z b c a g : ℤ}

private theorem half_iff (n : ℤ) : (∃ g, Sign g ∧ 2 * g = n) ↔ n = 2 ∨ n = -2 := by
  constructor
  · rintro ⟨g, hg, eq⟩
    unfold Sign at hg
    omega
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, by decide⟩
    · exact ⟨-1, Or.inr rfl, by decide⟩

/-- A single arm tests the product of three input signs. -/
theorem arm_iff (hz : Sign z) (hb : Sign b) (hc : Sign c) (ha : Sign a) :
    (∃ g, Sign g ∧ 2 * g = z + b + c - a) ↔ z * b * c = a := by
  rw [half_iff]
  rcases hz with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases ha with rfl | rfl <;> decide

theorem arm_unique (hz : Sign z) (hb : Sign b) (hc : Sign c) (ha : Sign a)
    (ok : z * b * c = a) : ∃! g, Sign g ∧ 2 * g = z + b + c - a := by
  obtain ⟨g, hg, eq⟩ := (arm_iff hz hb hc ha).mpr ok
  exact ⟨g, ⟨hg, eq⟩, fun g' ⟨_, eq'⟩ => by omega⟩

/-- Arbitrary integer solutions induce the binary recurrence. -/
theorem arm_parity (eq : 2 * g = z + b + c - a) :
    (a : ZMod 2) = z + b + c := by
  have step : a = z + b + c - 2 * g := by omega
  rw [step, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_add,
    show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, sub_zero]

variable {zv cv zw cw h h' : ℤ}

def Paired (zv cv zw cw h h' : ℤ) : Prop :=
  2 * h = zv + cv + zw - cw ∧ 2 * h' = zw + cw + zv - cv

private theorem cancel_sign {u x y : ℤ} (hx : Sign x) : u * x = y ↔ u = x * y := by
  rcases hx with rfl | rfl <;> simp
  omega

/-- A pair of arms admits signed outputs exactly when the edge
synchronizes the two local products. -/
theorem paired_iff (hv : Sign zv) (hv' : Sign cv) (hw : Sign zw) (hw' : Sign cw) :
    (∃ h h', Sign h ∧ Sign h' ∧ Paired zv cv zw cw h h') ↔ zv * cv = zw * cw := by
  constructor
  · rintro ⟨h, h', hh, _, eq, _⟩
    exact (cancel_sign hw).mp ((arm_iff hv hv' hw hw').mp ⟨h, hh, eq⟩)
  · intro ok
    obtain ⟨h, hh, eq⟩ := (arm_iff hv hv' hw hw').mpr ((cancel_sign hw).mpr ok)
    obtain ⟨h', hh', eq'⟩ := (arm_iff hw hw' hv hv').mpr ((cancel_sign hv).mpr ok.symm)
    exact ⟨h, h', hh, hh', eq, eq'⟩

theorem paired_unique (hv : Sign zv) (hv' : Sign cv) (hw : Sign zw) (hw' : Sign cw)
    (ok : zv * cv = zw * cw) :
    ∃! p : ℤ × ℤ, Sign p.1 ∧ Sign p.2 ∧ Paired zv cv zw cw p.1 p.2 := by
  obtain ⟨h, h', hh, hh', eq, eq'⟩ := (paired_iff hv hv' hw hw').mpr ok
  refine ⟨(h,h'), ⟨hh, hh', eq, eq'⟩, ?_⟩
  rintro ⟨x,y⟩ ⟨_, _, ex, ey⟩
  exact Prod.ext (by omega) (by omega)

/-- Reduction of the first arm synchronizes the endpoint parities. -/
theorem paired_parity (eq : Paired zv cv zw cw h h') :
    (zv : ZMod 2) + cv = (zw : ZMod 2) + cw := by
  rw [arm_parity eq.1]
  exact (show ∀ x y : ZMod 2, x = y + (x + y) by decide) _ _

/-- Add the equations before cancelling two over the integers. -/
theorem paired_sum (eq : Paired zv cv zw cw h h') : h + h' = zv + zw := by
  unfold Paired at eq
  omega

/-- For signed outputs, preserving the sum preserves the unordered pair. -/
theorem paired_route (hv : Sign zv) (hw : Sign zw) (hh : Sign h) (hh' : Sign h')
    (eq : Paired zv cv zw cw h h') :
    (h = zv ∧ h' = zw) ∨ (h = zw ∧ h' = zv) := by
  have := paired_sum eq
  unfold Sign at *
  omega

theorem paired_product (hv : Sign zv) (hw : Sign zw) (hh : Sign h) (hh' : Sign h')
    (eq : Paired zv cv zw cw h h') : h * h' = zv * zw := by
  rcases paired_route hv hw hh hh' eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact mul_comm _ _

section Indicator

open Finset

variable {X : Type*} [DecidableEq X]

/-- A single negative entry in a column of positive signs. -/
def oneHot (i x : X) : ℤ := 1 - 2 * (if x = i then 1 else 0)

theorem oneHot_sum (A : Finset X) (i : X) :
    ∑ x ∈ A, oneHot i x = (A.card : ℤ) - 2 * (if i ∈ A then 1 else 0) := by
  simp only [oneHot, sum_sub_distrib, ← mul_sum]
  simp

/-- Negating the rows selected by a label changes the half-sum by
the signed sum on those rows. When both cardinalities are even the
two columns therefore have the same binary reading. -/
theorem oneHot_parity (A : Finset X) (i : X) (l : X → Bool)
    (size : A.card % 2 = 0) (label : (A.filter fun x => l x).card % 2 = 0) :
    ∃ p q : ℤ, 2 * p = ∑ x ∈ A, oneHot i x ∧
      2 * q = ∑ x ∈ A, oneHot i x * (if l x then -1 else 1) ∧
      p % 2 = ((A.card : ℤ) / 2 + (if i ∈ A then 1 else 0)) % 2 ∧ q % 2 = p % 2 := by
  have flip (x : X) : oneHot i x * (if l x then -1 else 1) =
      oneHot i x - 2 * (if l x then oneHot i x else 0) := by
    cases l x <;> simp
    omega
  simp only [flip, sum_sub_distrib, ← mul_sum, ← sum_filter, oneHot_sum]
  let p := (A.card : ℤ) / 2 - (if i ∈ A then 1 else 0)
  refine ⟨p, p - ((A.filter fun x => l x).card : ℤ) +
    2 * (if i ∈ A.filter (fun x => l x) then 1 else 0), ?_⟩
  unfold p
  omega

end Indicator

assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.oneHot_sum
assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.oneHot_parity

assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.arm_iff
assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.arm_unique
assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.arm_parity
assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.paired_iff
assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.paired_unique
assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.paired_parity
assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.paired_sum
assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.paired_route
assert_kernel_only TetraStereo.Combinatorics.ContactSynchronize.paired_product

end TetraStereo.Combinatorics.ContactSynchronize
