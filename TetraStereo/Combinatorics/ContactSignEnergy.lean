import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import TetraStereo.KernelOnly

/-! # An obstruction to vanishing cross moments

Finite rows carry ordinary and boundary coefficients. If the two weighted
scores cancel on every row, the contraction of the cross moments is the
negative energy of the ordinary score. Positive masses and one nonzero
score force a strictly negative weighted entry.
-/

namespace TetraStereo.Combinatorics.ContactSignEnergy

open Finset

variable {R I J : Type*} [Fintype R] [Fintype I] [Fintype J]

/-- The row score for either set of coefficients. -/
def score (a : R → I → ℤ) (w : I → ℤ) (r : R) : ℤ := ∑ i, a r i * w i

/-- Unnormalized cross moment between an ordinary and a boundary column. -/
def cross (a : R → I → ℤ) (b : R → J → ℤ) (m : R → ℤ) (i : I) (j : J) : ℤ :=
  ∑ r, m r * a r i * b r j

variable (a : R → I → ℤ) (b : R → J → ℤ) (m : R → ℤ) (w : I → ℤ) (g : J → ℤ)

/-- Reordering the sums needs no constraint on the scores or the masses. -/
theorem contract :
    (∑ i, w i * ∑ j, g j * cross a b m i j) =
      ∑ r, m r * score a w r * score b g r := by
  have inner (i : I) :
      (∑ j, g j * cross a b m i j) = ∑ r, m r * a r i * score b g r := by
    simp only [cross, score, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
    simp only [mul_comm, mul_left_comm]
  simp_rw [inner, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [show score a w r = ∑ i, a r i * w i from rfl, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- A rowwise balance equation determines the signed contraction exactly. -/
theorem energy (balance : ∀ r, score a w r = -score b g r) :
    (∑ i, w i * ∑ j, g j * cross a b m i j) =
      -(∑ r, m r * score a w r ^ 2) := by
  rw [contract, ← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  have inv : score b g r = -score a w r := by rw [balance, neg_neg]
  rw [inv, mul_neg, sq, mul_assoc]

/-- Strict negativity requires only one active row when all masses are positive. -/
theorem negative (balance : ∀ r, score a w r = -score b g r)
    (positive : ∀ r, 0 < m r) (active : ∃ r, score a w r ≠ 0) :
    (∑ i, w i * ∑ j, g j * cross a b m i j) < 0 := by
  rw [energy a b m w g balance, neg_lt_zero]
  obtain ⟨r, hr⟩ := active
  apply sum_pos' (fun t _ => mul_nonneg (positive t).le (sq_nonneg _))
  exact ⟨r, mem_univ _, mul_pos (positive r) (sq_pos_of_ne_zero hr)⟩

/-- One cross moment opposes its coefficient product. -/
theorem negative_entry (balance : ∀ r, score a w r = -score b g r)
    (positive : ∀ r, 0 < m r) (active : ∃ r, score a w r ≠ 0) :
    ∃ i j, w i * g j * cross a b m i j < 0 := by
  by_contra! h
  apply (negative a b m w g balance positive active).not_ge
  refine sum_nonneg fun i _ => ?_
  rw [mul_sum]
  exact sum_nonneg fun j _ => by rw [← mul_assoc]; exact h i j

/-- In particular the cross matrix cannot vanish identically. -/
theorem nonzero_entry (balance : ∀ r, score a w r = -score b g r)
    (positive : ∀ r, 0 < m r) (active : ∃ r, score a w r ≠ 0) :
    ∃ i j, cross a b m i j ≠ 0 := by
  obtain ⟨i, j, h⟩ := negative_entry a b m w g balance positive active
  refine ⟨i, j, fun e => ?_⟩
  simp [e] at h

end TetraStereo.Combinatorics.ContactSignEnergy

assert_kernel_only TetraStereo.Combinatorics.ContactSignEnergy.contract
assert_kernel_only TetraStereo.Combinatorics.ContactSignEnergy.energy
assert_kernel_only TetraStereo.Combinatorics.ContactSignEnergy.negative
assert_kernel_only TetraStereo.Combinatorics.ContactSignEnergy.negative_entry
assert_kernel_only TetraStereo.Combinatorics.ContactSignEnergy.nonzero_entry
