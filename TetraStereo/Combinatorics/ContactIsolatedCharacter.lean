import TetraStereo.Combinatorics.ContactPuncturedProduct

/-! # Character sums supported at the origin of a binary cube

Orthogonality recovers the total weight at each frequency, including
when several terms share that frequency. If the sum vanishes away from
zero, all these totals coincide. A nonzero value at zero therefore
forces every frequency to occur. Products use pairs of terms and sums
use disjoint unions, so the bounds count terms before any cancellation.
-/

namespace TetraStereo.Combinatorics.ContactIsolatedCharacter

open Finset
open ContactPuncturedProduct (Cube chi phase chi_add orthogonal)
open scoped Classical
noncomputable section

/-- A family of terms with arbitrary integer weights and repeated frequencies allowed. -/
structure Series (B I : Type*) where
  freq : I → Cube B
  weight : I → ℤ

variable {B I J K L : Type*}

def times (f : Series B I) (g : Series B J) : Series B (I × J) where
  freq ij := f.freq ij.1 + g.freq ij.2
  weight ij := f.weight ij.1 * g.weight ij.2

def plus (f : Series B I) (g : Series B J) : Series B (I ⊕ J) where
  freq := Sum.elim f.freq g.freq
  weight := Sum.elim f.weight g.weight

variable [Fintype B] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  (f : Series B I) (g : Series B J) (h : Series B K) (k : Series B L)

def eval (b : Cube B) : ℤ := ∑ i, f.weight i * chi b (f.freq i)

theorem eval_times (b : Cube B) :
    eval (times f g) b = eval f b * eval g b := by
  simp only [eval, times, Fintype.sum_prod_type, chi_add, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem eval_plus (b : Cube B) :
    eval (plus f g) b = eval f b + eval g b := by
  simp only [eval, plus, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem coefficient (x : Cube B) :
    (∑ b, eval f b * chi b x) =
      (∑ i with f.freq i = x, f.weight i) * (Fintype.card (Cube B) : ℤ) := by
  simp only [eval, sum_mul, mul_assoc]
  rw [sum_comm, sum_filter]
  simp_rw [← mul_sum, orthogonal]
  simp [mul_ite]

/-- The isolated value is a multiple of the cube size at every frequency. -/
theorem weight_identity (away : ∀ b, b ≠ 0 → eval f b = 0) (x : Cube B) :
    (∑ i with f.freq i = x, f.weight i) * (Fintype.card (Cube B) : ℤ) = eval f 0 := by
  rw [← coefficient, Fintype.sum_eq_single 0]
  · simp [chi, phase]
  · intro b hb
    rw [away b hb, zero_mul]

theorem covers (away : ∀ b, b ≠ 0 → eval f b = 0) (nz : eval f 0 ≠ 0) :
    Function.Surjective f.freq := by
  intro x
  by_contra! miss
  apply nz
  rw [← weight_identity f away x, sum_filter]
  simp [miss]

theorem size (away : ∀ b, b ≠ 0 → eval f b = 0) (nz : eval f 0 ≠ 0) :
    Fintype.card (Cube B) ≤ Fintype.card I :=
  Fintype.card_le_of_surjective f.freq (covers f away nz)

theorem product_size (away : ∀ b, b ≠ 0 → eval f b * eval g b = 0)
    (nz : eval f 0 * eval g 0 ≠ 0) :
    Fintype.card (Cube B) ≤ Fintype.card I * Fintype.card J := by
  rw [← Fintype.card_prod]
  apply size (times f g)
  · simpa only [eval_times] using away
  · simpa only [eval_times] using nz

theorem two_products_size
    (away : ∀ b, b ≠ 0 → eval f b * eval g b + eval h b * eval k b = 0)
    (nz : eval f 0 * eval g 0 + eval h 0 * eval k 0 ≠ 0) :
    Fintype.card (Cube B) ≤
      Fintype.card I * Fintype.card J + Fintype.card K * Fintype.card L := by
  rw [← Fintype.card_prod, ← Fintype.card_prod, ← Fintype.card_sum]
  apply size (plus (times f g) (times h k))
  · simpa only [eval_plus, eval_times] using away
  · simpa only [eval_plus, eval_times] using nz

end
end TetraStereo.Combinatorics.ContactIsolatedCharacter

assert_kernel_only TetraStereo.Combinatorics.ContactIsolatedCharacter.eval_times
assert_kernel_only TetraStereo.Combinatorics.ContactIsolatedCharacter.eval_plus
assert_kernel_only TetraStereo.Combinatorics.ContactIsolatedCharacter.coefficient
assert_kernel_only TetraStereo.Combinatorics.ContactIsolatedCharacter.weight_identity
assert_kernel_only TetraStereo.Combinatorics.ContactIsolatedCharacter.covers
assert_kernel_only TetraStereo.Combinatorics.ContactIsolatedCharacter.size
assert_kernel_only TetraStereo.Combinatorics.ContactIsolatedCharacter.product_size
assert_kernel_only TetraStereo.Combinatorics.ContactIsolatedCharacter.two_products_size
