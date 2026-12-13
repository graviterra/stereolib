import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TetraStereo.KernelOnly

/-! # Squared correlation distances from relative registrations

A feature sum counts every element of a finite group, including repeated
images under a stabilizer. When the feature dot product is invariant under
simultaneous transport, a sum over relative registrations computes the
squared distance between these sums. The action need not be faithful or
commutative, and the configuration space need not be finite.
-/

namespace TetraStereo.Combinatorics.RegistrationKernel

variable {I X K : Type*} [CommRing K]

/-- The dot product restricted to the selected features. -/
def kernel (s : Finset I) (φ : I → X → K) (x y : X) : K :=
  ∑ i ∈ s, φ i x * φ i y

section Action

variable (G : Type*) [Group G] [Fintype G] [MulAction G X]

/-- Unnormalized feature sums under every registration. -/
def moment (φ : I → X → K) (i : I) (x : X) : K :=
  ∑ g : G, φ i (g • x)

/-- A comparison requiring only one pass over the group. -/
def discrepancy (s : Finset I) (φ : I → X → K) (x y : X) : K :=
  ∑ g : G, (kernel s φ x (g • x) + kernel s φ y (g • y) - 2 * kernel s φ x (g • y))

variable {s : Finset I} {φ : I → X → K}
    (hinv : ∀ (g : G) (x y : X), kernel s φ (g • x) (g • y) = kernel s φ x y)

include hinv

/-- Fix the first registration by reindexing the second one. -/
theorem moment_product (x y : X) :
    ∑ i ∈ s, moment G φ i x * moment G φ i y =
      (Fintype.card G : K) * ∑ g : G, kernel s φ x (g • y) := by
  have row (a : G) :
      ∑ b : G, kernel s φ (a • x) (b • y) = ∑ g : G, kernel s φ x (g • y) := by
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ ?_
    intro g
    rw [Equiv.coe_mulLeft, mul_smul, hinv]
  unfold moment
  conv_lhs =>
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a : G, ∑ b : G, kernel s φ (a • x) (b • y) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold kernel
      rw [Finset.sum_comm]
    _ = _ := by simp only [row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Squared distance of unnormalized moments, computed from three
single sums of kernels using the same group action. -/
theorem squared_distance (x y : X) :
    ∑ i ∈ s, (moment G φ i x - moment G φ i y) ^ 2 =
      (Fintype.card G : K) * discrepancy G s φ x y := by
  have expand (u v : K) : (u - v) ^ 2 = u * u + v * v - 2 * (u * v) := by ring
  simp only [expand, discrepancy, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, moment_product G hinv]
  ring

/-- In ordered scalars, cancellation across features cannot mask a
disagreement. The zero test does not require division by the group size. -/
theorem discrepancy_eq_zero_iff [LinearOrder K] [IsStrictOrderedRing K] (x y : X) :
    discrepancy G s φ x y = 0 ↔ ∀ i ∈ s, moment G φ i x = moment G φ i y := by
  have card : (Fintype.card G : K) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  rw [← mul_eq_zero_iff_left card, ← squared_distance G hinv]
  simp only [sq, Finset.sum_mul_self_eq_zero_iff, sub_eq_zero]

end Action

/-- Product of local readings on one subset, including the empty product. -/
def siteProduct (v : I → X → K) (t : Finset I) (x : X) : K := ∏ i ∈ t, v i x

/-- Each power of the parameter selects one subset size. This expansion
works without any assumption about how the readings transform. -/
theorem site_expansion (s : Finset I) (v : I → X → K) (x y : X) (z : K) :
    ∏ i ∈ s, (1 + z * (v i x * v i y)) =
      ∑ d ∈ Finset.range (s.card + 1), z ^ d * kernel (s.powersetCard d) (siteProduct v) x y := by
  rw [Finset.prod_one_add, Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro d _
  rw [kernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [siteProduct, Finset.prod_mul_distrib, Finset.prod_const,
    (Finset.mem_powersetCard.mp ht).2]

section Binary

variable (G : Type*) [Group G] [Fintype G] [MulAction G X]
    [LinearOrder K] [IsStrictOrderedRing K]
    {s : Finset I} {v : I → X → K}
    (sign : ∀ i ∈ s, ∀ x, v i x = 1 ∨ v i x = -1)
    (separate : ∀ a b, (∀ i ∈ s, v i a = v i b) → a = b)

include sign separate

/-- All subset moments recover the orbit whenever the signed readings
distinguish configurations. Individual features need not be invariant. -/
theorem binary_moments_iff (x y : X) :
    (∀ t ∈ s.powerset, moment G (siteProduct v) t x = moment G (siteProduct v) t y) ↔
      ∃ g : G, x = g • y := by
  constructor
  · intro agree
    let matchWeight (b : X) := ∏ i ∈ s, (1 + v i x * v i b)
    have expand (b : X) :
        ∑ g : G, matchWeight (g • b) =
          ∑ t ∈ s.powerset, siteProduct v t x * moment G (siteProduct v) t b := by
      simp only [matchWeight, Finset.prod_one_add, Finset.prod_mul_distrib, siteProduct,
        moment, Finset.mul_sum]
      rw [Finset.sum_comm]
    have pos : 0 < ∑ g : G, matchWeight (g • x) := by
      apply Finset.sum_pos'
      · intro g _
        apply Finset.prod_nonneg
        intro i hi
        rcases sign i hi x with h|h <;> rcases sign i hi (g • x) with k|k <;> simp [h, k]
      · refine ⟨1, Finset.mem_univ _, ?_⟩
        rw [one_smul]
        exact Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg _)
    have eq : ∑ g : G, matchWeight (g • x) = ∑ g : G, matchWeight (g • y) := by
      rw [expand, expand]
      exact Finset.sum_congr rfl fun t ht => congrArg _ (agree t ht)
    rw [eq] at pos
    by_contra miss
    apply pos.ne'
    apply Finset.sum_eq_zero
    intro g _
    by_contra nz
    apply miss
    refine ⟨g, separate _ _ ?_⟩
    intro i hi
    have hne := (Finset.prod_ne_zero_iff.mp nz) i hi
    rcases sign i hi x with h|h <;> rcases sign i hi (g • y) with k|k <;> simp [h, k] at hne ⊢
  · rintro ⟨g, rfl⟩ t _
    unfold moment
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ ?_
    intro a
    rw [Equiv.coe_mulRight, mul_smul]

/-- If each fixed-degree kernel is invariant under simultaneous transport,
the relative-registration tests through the number of sites are complete. -/
theorem binary_discrepancies_iff
    (hinv : ∀ d ≤ s.card, ∀ (g : G) (a b : X),
      kernel (s.powersetCard d) (siteProduct v) (g • a) (g • b) =
        kernel (s.powersetCard d) (siteProduct v) a b) (x y : X) :
    (∀ d ≤ s.card, discrepancy G (s.powersetCard d) (siteProduct v) x y = 0) ↔
      ∃ g : G, x = g • y := by
  rw [← binary_moments_iff G sign separate]
  constructor
  · intro agree t ht
    have sub := Finset.mem_powerset.mp ht
    have le := Finset.card_le_card sub
    exact (discrepancy_eq_zero_iff G (hinv t.card le) x y).mp (agree t.card le) t
      (Finset.mem_powersetCard.mpr ⟨sub, rfl⟩)
  · intro agree d hd
    apply (discrepancy_eq_zero_iff G (hinv d hd) x y).mpr
    exact fun t ht => agree t (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp ht).1)

end Binary

assert_kernel_only TetraStereo.Combinatorics.RegistrationKernel.moment_product
assert_kernel_only TetraStereo.Combinatorics.RegistrationKernel.squared_distance
assert_kernel_only TetraStereo.Combinatorics.RegistrationKernel.discrepancy_eq_zero_iff
assert_kernel_only TetraStereo.Combinatorics.RegistrationKernel.site_expansion
assert_kernel_only TetraStereo.Combinatorics.RegistrationKernel.binary_moments_iff
assert_kernel_only TetraStereo.Combinatorics.RegistrationKernel.binary_discrepancies_iff

end TetraStereo.Combinatorics.RegistrationKernel
