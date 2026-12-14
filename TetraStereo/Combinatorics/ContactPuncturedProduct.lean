import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # An additive product covering the punctured binary cube

Suppose the sum of independently chosen contributions represents each
nonzero binary word exactly once and never represents zero. Each
nonconstant Walsh coefficient of each factor is an integer unit.
Parseval then forces every nonsingleton factor to have the size of the
entire punctured cube. The factors can have different finite types.
-/

namespace TetraStereo.Combinatorics.ContactPuncturedProduct

open Finset
open scoped Classical
noncomputable section

abbrev Cube (B : Type*) := B → ZMod 2

variable {B J A : Type*} [Fintype B]

def phase (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private theorem phase_add (x y : ZMod 2) : phase (x + y) = phase x * phase y := by
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;> decide

def chi (b x : Cube B) := phase (∑ i, b i * x i)

theorem chi_add (b x y : Cube B) : chi b (x + y) = chi b x * chi b y := by
  simp only [chi, Pi.add_apply, mul_add, sum_add_distrib, phase_add]

private theorem symm (b x : Cube B) : chi b x = chi x b := by
  simp only [chi, mul_comm]

@[simp] private theorem at_zero (b : Cube B) : chi b 0 = 1 := by simp [chi, phase]

theorem chi_sum [Fintype J] (b : Cube B) (f : J → Cube B) :
    chi b (∑ j, f j) = ∏ j, chi b (f j) := by
  suffices ∀ s : Finset J, chi b (∑ j ∈ s, f j) = ∏ j ∈ s, chi b (f j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, chi_add, ih]

theorem cancel {b : Cube B} (nz : b ≠ 0) : ∑ x, chi b x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  let t : Cube B := fun j => if i = j then 1 else 0
  have ht : chi b t = -1 := by simp [chi, t, mul_ite, phase, hi]
  have shift : (∑ x, chi b (x + t)) = ∑ x, chi b x :=
    Fintype.sum_equiv (Equiv.addRight t) _ (chi b) fun _ => rfl
  simp only [chi_add, ht, mul_neg_one, sum_neg_distrib] at shift
  omega

theorem punctured {b : Cube B} (nz : b ≠ 0) :
    (∑ x : {x : Cube B // x ≠ 0}, chi b x) = -1 := by
  rw [← sum_subtype (univ.erase 0) (by simp) (chi b)]
  have eq := sum_erase_add univ (chi b) (mem_univ 0)
  rw [at_zero, cancel nz] at eq
  omega

theorem orthogonal (x y : Cube B) :
    (∑ b, chi b x * chi b y) = if x = y then (Fintype.card (Cube B) : ℤ) else 0 := by
  have twice (z : Cube B) : z + z = 0 := by
    funext i
    exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
  simp only [← chi_add]
  split
  · subst y
    simp [twice]
  · rename_i ne
    simp_rw [symm _ (x + y)]
    exact cancel (fun e => ne (add_right_cancel (e.trans (twice y).symm)))

variable [Fintype A]

def coeff (f : A → Cube B) (b : Cube B) : ℤ := ∑ a, chi b (f a)

theorem parseval {f : A → Cube B} (hf : Function.Injective f) :
    (∑ b, coeff f b ^ 2) = (Fintype.card A : ℤ) * Fintype.card (Cube B) := by
  simp only [coeff, sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ a, (∑ b, ∑ c, chi b (f a) * chi b (f c)) =
      ∑ c, ∑ b, chi b (f a) * chi b (f c) from fun _ => sum_comm]
  simp [orthogonal, hf.eq_iff]

theorem size {f : A → Cube B} (hf : Function.Injective f)
    (unit : ∀ b, b ≠ 0 → coeff f b ^ 2 = 1) :
    Fintype.card A = 1 ∨ Fintype.card A + 1 = Fintype.card (Cube B) := by
  have h := parseval hf
  rw [← sum_erase_add _ _ (mem_univ 0), sum_congr rfl
    (fun b hb => unit b (mem_erase.mp hb).1)] at h
  have z : coeff f 0 = Fintype.card A := by simp [coeff, chi, phase]
  rw [z, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ 0), card_univ,
    Nat.cast_sub (Fintype.card_pos), Nat.cast_one] at h
  have p : ((Fintype.card A : ℤ) - 1) *
      (Fintype.card A + 1 - (Fintype.card (Cube B) : ℤ)) = 0 := by linarith
  rcases mul_eq_zero.mp p with e | e <;> omega

variable [Fintype J] {X : J → Type*} [∀ j, Fintype (X j)]
  (f : ∀ j, X j → Cube B)
  (e : (∀ j, X j) ≃ {x : Cube B // x ≠ 0})
  (decomp : ∀ a, (e a).val = ∑ j, f j (a j))

include decomp

theorem product {b : Cube B} (nz : b ≠ 0) : (∏ j, coeff (f j) b) = -1 := by
  unfold coeff
  rw [Fintype.prod_sum, ← punctured nz]
  apply Fintype.sum_equiv e
  intro a
  rw [decomp, chi_sum]

theorem unit_coeff (i : J) {b : Cube B} (nz : b ≠ 0) : coeff (f i) b ^ 2 = 1 := by
  have d := dvd_prod_of_mem (fun j => coeff (f j) b) (mem_univ i)
  rw [product f e decomp nz] at d
  have u : IsUnit (coeff (f i) b) := isUnit_of_dvd_unit d (isUnit_one.neg)
  rcases Int.isUnit_iff.mp u with h | h <;> simp [h]

variable [∀ j, Nonempty (X j)]

omit [Fintype B] [∀ j, Fintype (X j)] in
theorem injective (i : J) : Function.Injective (f i) := by
  intro a b hab
  let t : ∀ j, X j := fun j => Classical.choice (inferInstance : Nonempty (X j))
  have eq : Function.update t i a = Function.update t i b := by
    apply e.injective
    apply Subtype.ext
    rw [decomp, decomp]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simpa using hab
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  simpa using congrFun eq i

theorem factor_size (i : J) :
    Fintype.card (X i) = 1 ∨ Fintype.card (X i) + 1 = Fintype.card (Cube B) :=
  size (injective f e decomp i) (fun _ nz => unit_coeff f e decomp i nz)

/-- Once one factor has more than one choice, every other factor is a singleton. -/
theorem unique_factor (i : J) (hi : 1 < Fintype.card (X i)) (j : J) (ne : j ≠ i) :
    Fintype.card (X j) = 1 := by
  have count := Fintype.card_congr e
  have total : Fintype.card {x : Cube B // x ≠ 0} = Fintype.card (Cube B) - 1 := by
    simp
  rw [Fintype.card_pi, total, ← mul_prod_erase _ _ (mem_univ i)] at count
  have big := (factor_size f e decomp i).resolve_left (ne_of_gt hi)
  have rest : (∏ k ∈ univ.erase i, Fintype.card (X k)) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card (X i) by omega)
    rw [count, mul_one]
    omega
  exact Nat.dvd_one.mp (rest ▸ dvd_prod_of_mem (fun k => Fintype.card (X k))
    (mem_erase.mpr ⟨ne, mem_univ _⟩))

end
end TetraStereo.Combinatorics.ContactPuncturedProduct

assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.chi_add
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.chi_sum
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.cancel
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.punctured
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.orthogonal
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.parseval
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.size
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.product
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.unit_coeff
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.injective
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.factor_size
assert_kernel_only TetraStereo.Combinatorics.ContactPuncturedProduct.unique_factor
