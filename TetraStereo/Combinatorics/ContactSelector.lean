import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # The diagonal-toggle selector

A binary design has order 4q-1, row and column weights 2q, and distinct
column intersections q. Toggle the diagonal and add a shared scalar to
each signed row equation with coefficient one minus the new row sum.
For q at least four, integer solutions have at most one exceptional input
sign. The products of input and output signs give the constant positive
word or a signed design column. Both diagonal types force integrality
even when the scalar is initially real.
-/

namespace TetraStereo.Combinatorics.ContactSelector

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

def Sign (a : ℤ) : Prop := a = 1 ∨ a = -1

def row (H : I → I → ℤ) (s : I → ℤ) (j : I) : ℤ := ∑ i, H j i * s i

def weight (H : I → I → ℤ) (j : I) : ℤ := ∑ i, H j i

def toggle (H : I → I → ℤ) (j i : I) : ℤ :=
  if j = i then 1 - H j i else H j i

structure Design (H : I → I → ℤ) (q : ℤ) : Prop where
  large : 4 ≤ q
  size : (Fintype.card I : ℤ) = 4 * q - 1
  bit : ∀ j i, H j i = 0 ∨ H j i = 1
  rows : ∀ j, weight H j = 2 * q
  cols : ∀ i, (∑ j, H j i) = 2 * q
  overlap : ∀ i k, i ≠ k → (∑ j, H j i * H j k) = q

variable {H : I → I → ℤ} {q g : ℤ} {s t : I → ℤ}

omit [DecidableEq I] in
private theorem signed_sum (hs : ∀ i, Sign (s i)) (c : I → ℤ) :
    ∃ k : ℤ, (∑ i, c i * s i) = (∑ i, c i) + 2 * k := by
  refine ⟨∑ i, if s i = 1 then 0 else -c i, ?_⟩
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases hs i with h | h <;> simp [h]
  ring

omit [DecidableEq I] in
private theorem expand (H : I → I → ℤ) (s : I → ℤ) :
    (∑ j, row H s j ^ 2) = ∑ i, ∑ k, (∑ j, H j i * H j k) * (s i * s k) := by
  simp only [row, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

omit [DecidableEq I] in
theorem norm_identity (D : Design H q) (hs : ∀ i, Sign (s i)) :
    (∑ j, row H s j ^ 2) = q * ((Fintype.card I : ℤ) + (∑ i, s i) ^ 2) := by
  classical
  have diag (i : I) : (∑ j, H j i * H j i) = 2 * q := by
    rw [← D.cols i]
    apply sum_congr rfl
    intro j _
    rcases D.bit j i with h | h <;> simp [h]
  have part (i : I) : (∑ k, (∑ j, H j i * H j k) * (s i * s k)) =
      q * s i * (∑ k, s k) + q := by
    calc
      _ = ∑ k, (q * s i * s k + if i = k then q else 0) := by
        apply sum_congr rfl
        intro k _
        by_cases eq : i = k
        · subst k
          rw [diag, if_pos rfl]
          rcases hs i with h | h <;> rw [h] <;> ring
        · rw [D.overlap i k eq, if_neg eq]
          ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
  rw [expand]
  simp only [part, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  ring

private theorem toggled_row (H : I → I → ℤ) (s : I → ℤ) (j : I) :
    row (toggle H) s j = row H s j + (1 - 2 * H j j) * s j := by
  calc
    _ = ∑ i, (H j i * s i + if j = i then (1 - 2 * H j j) * s j else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases eq : j = i
      · subst i
        simp [toggle]
        ring
      · simp [toggle, eq]
    _ = _ := by rw [sum_add_distrib]; simp [row]

theorem toggled_weight (D : Design H q) (j : I) :
    weight (toggle H) j = 2 * q + (1 - 2 * H j j) := by
  simpa [row, ← D.rows j, weight] using toggled_row H (fun _ => 1) j

omit [Fintype I] in
private theorem toggle_bit (bit : ∀ j i, H j i = 0 ∨ H j i = 1) (j i : I) :
    toggle H j i = 0 ∨ toggle H j i = 1 := by
  unfold toggle
  have := bit j i
  split <;> omega

def Equations (H : I → I → ℤ) (s t : I → ℤ) (g : ℤ) : Prop :=
  ∀ j, t j = row (toggle H) s j + (1 - weight (toggle H) j) * g

/-- At zero shared scalar every original row would have magnitude at most
two, contradicting the norm identity even at the boundary q = 4. -/
theorem nonzero (D : Design H q) (hs : ∀ i, Sign (s i)) (ht : ∀ j, Sign (t j))
    (eq : Equations H s t g) : g ≠ 0 := by
  intro zero
  subst g
  have upper (j : I) : row H s j ^ 2 ≤ 4 := by
    have h := eq j
    rw [toggled_row, mul_zero, add_zero] at h
    have small : -2 ≤ row H s j ∧ row H s j ≤ 2 := by
      have st := ht j
      unfold Sign at st
      have := D.bit j j
      rcases hs j with e | e <;> rw [e] at h <;> omega
    nlinarith [small.1, small.2]
  have bound := sum_le_sum (s := univ) (fun j _ => upper j)
  rw [norm_identity D hs, sum_const, card_univ, nsmul_eq_mul] at bound
  obtain ⟨k, odd⟩ := signed_sum hs (fun _ => 1)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at odd
  have size := D.size
  have large := D.large
  have nz : (∑ i, s i) ≠ 0 := by omega
  have one : 1 ≤ (∑ i, s i) ^ 2 := by
    rcases (show (∑ i, s i) ≤ -1 ∨ 1 ≤ (∑ i, s i) by omega) with h | h <;> nlinarith only [h]
  have pos : (0 : ℤ) ≤ Fintype.card I := by omega
  nlinarith only [bound, mul_le_mul_of_nonneg_left one (show 0 ≤ q by omega),
    mul_le_mul_of_nonneg_right large pos, large]

theorem scalar_sign (D : Design H q) (hs : ∀ i, Sign (s i)) (ht : ∀ j, Sign (t j))
    (eq : Equations H s t g) : Sign g := by
  have hq := D.large
  have size := D.size
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have bounds (i : I) : -(toggle H j i) ≤ toggle H j i * s i ∧
      toggle H j i * s i ≤ toggle H j i := by
    rcases hs i with h | h <;> rw [h] <;> have := toggle_bit D.bit j i <;> omega
  have low : -weight (toggle H) j ≤ row (toggle H) s j := by
    rw [weight, ← sum_neg_distrib]
    exact sum_le_sum fun i _ => (bounds i).1
  have high : row (toggle H) s j ≤ weight (toggle H) j :=
    sum_le_sum fun i _ => (bounds i).2
  have wt : 7 ≤ weight (toggle H) j := by
    rw [toggled_weight D]
    have := D.bit j j
    omega
  have mag := ht j
  unfold Sign at mag
  have nz := nonzero D hs ht eq
  unfold Sign
  by_contra bad
  rcases (show 2 ≤ g ∨ g ≤ -2 by omega) with h | h
  · nlinarith only [eq j, high, wt, h, show -1 ≤ t j by omega]
  · nlinarith only [eq j, low, wt, h, show t j ≤ 1 by omega]

/-- Toggling the diagonal can destroy at most two common rows. -/
theorem common_row (D : Design H q) {i k : I} (ne : i ≠ k) :
    ∃ j, toggle H j i = 1 ∧ toggle H j k = 1 := by
  by_contra miss
  have bound (j : I) : H j i * H j k ≤
      (if j = i then 1 else 0) + (if j = k then 1 else 0) := by
    have prod : H j i * H j k ≤ 1 := by
      rcases D.bit j i with a | a <;> rw [a] <;> have := D.bit j k <;> omega
    by_cases ji : j = i
    · rw [if_pos ji]
      split <;> omega
    by_cases jk : j = k
    · rw [if_neg ji, if_pos jk]
      omega
    have notBoth : ¬(H j i = 1 ∧ H j k = 1) := by
      intro both
      exact miss ⟨j, by simpa [toggle, ji, jk] using both⟩
    rw [if_neg ji, if_neg jk]
    rcases D.bit j i with a | a <;> rw [a] <;> have := D.bit j k <;> omega
  have le := sum_le_sum (s := univ) (fun j _ => bound j)
  rw [D.overlap i k ne, sum_add_distrib] at le
  simp at le
  have := D.large
  omega

private theorem centered (eq : Equations H s t g) (j : I) :
    t j = g + ∑ i, toggle H j i * (s i - g) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [eq j, row, weight]
  ring

/-- Two exceptional columns would both contribute two to the same
nonnegative sum, which is bounded above by two. -/
theorem at_most_one (D : Design H q) (hs : ∀ i, Sign (s i)) (ht : ∀ j, Sign (t j))
    (eq : Equations H s t g) (i k : I) (hi : s i ≠ g) (hk : s k ≠ g) : i = k := by
  by_contra ne
  obtain ⟨j, ji, jk⟩ := common_row D ne
  have sg := scalar_sign D hs ht eq
  have other (a : I) (h : s a ≠ g) : s a = -g := by
    have ha := hs a
    unfold Sign at ha sg
    omega
  let cost := fun a => -g * (toggle H j a * (s a - g))
  have pos (a : I) : 0 ≤ cost a := by
    dsimp [cost]
    rcases sg with e | e <;> rcases hs a with h | h <;>
      rcases toggle_bit D.bit j a with p | p <;> norm_num [e, h, p]
  have le : (∑ a ∈ ({i, k} : Finset I), cost a) ≤ ∑ a, cost a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => pos a)
  have lo : (∑ a ∈ ({i, k} : Finset I), cost a) = 4 := by
    rw [sum_pair ne]
    dsimp only [cost]
    rw [ji, jk, other i hi, other k hk]
    rcases sg with h | h <;> norm_num [h]
  have upper : (∑ a, cost a) ≤ 2 := by
    dsimp only [cost]
    rw [← mul_sum, show (∑ a, toggle H j a * (s a - g)) = t j - g by
      have := centered eq j
      omega]
    rcases sg with h | h <;> rcases ht j with e | e <;> norm_num [h, e]
  omega

/-- The selected column also identifies the unique exceptional input. -/
def Selected (H : I → I → ℤ) (s t : I → ℤ) (g : ℤ) : Prop :=
  Sign g ∧ (((∀ j, s j = g) ∧ (∀ j, s j * t j = 1)) ∨
    ∃ i, s i = -g ∧ (∀ k, k ≠ i → s k = g) ∧ ∀ j, s j * t j = 1 - 2 * H j i)

theorem integer_selector (D : Design H q) (hs : ∀ i, Sign (s i)) (ht : ∀ j, Sign (t j))
    (eq : Equations H s t g) : Selected H s t g := by
  have sg := scalar_sign D hs ht eq
  refine ⟨sg, ?_⟩
  by_cases all : ∀ i, s i = g
  · refine Or.inl ⟨all, ?_⟩
    intro j
    rw [centered eq j]
    rcases sg with h | h <;> simp [all, h]
  obtain ⟨i, hi⟩ := not_forall.mp all
  have flip : s i = -g := by
    have si := hs i
    unfold Sign at si sg
    omega
  have rest (k : I) (ne : k ≠ i) : s k = g :=
    by_contra fun diff => ne (at_most_one D hs ht eq k i diff hi)
  refine Or.inr ⟨i, flip, rest, ?_⟩
  intro j
  have tj : t j = g + toggle H j i * (s i - g) := by
    rw [centered eq j, sum_eq_single i]
    · intro k _ ne
      rw [rest k ne, sub_self, mul_zero]
    · simp
  rw [tj, flip, toggle]
  by_cases ji : j = i
  · rw [if_pos ji, ji, flip]
    rcases sg with h | h <;> rw [h] <;> ring
  · rw [if_neg ji, rest j ji]
    rcases sg with h | h <;> rw [h] <;> ring

/-- Row weights 2q+1 and 2q-1 differ by two. Subtracting the corresponding
real equations yields twice the scalar as an even integer. -/
theorem real_integral (D : Design H q) (hs : ∀ i, Sign (s i)) (ht : ∀ j, Sign (t j))
    (both : ∃ a b, H a a = 0 ∧ H b b = 1) (u : ℝ)
    (eq : ∀ j, (t j : ℝ) = row (toggle H) s j + (1 - (weight (toggle H) j : ℝ)) * u) :
    ∃ g : ℤ, u = (g : ℝ) := by
  obtain ⟨a, b, ha, hb⟩ := both
  have gap : weight (toggle H) a - weight (toggle H) b = 2 := by
    rw [toggled_weight D, toggled_weight D, ha, hb]
    ring
  have parity (j : I) : ∃ k : ℤ, row (toggle H) s j = weight (toggle H) j + 2 * k :=
    signed_sum hs (toggle H j)
  obtain ⟨ka, ea⟩ := parity a
  obtain ⟨kb, eb⟩ := parity b
  let z := row (toggle H) s a - t a - (row (toggle H) s b - t b)
  have even : z = 2 * (z / 2) := by
    have ta := ht a
    have tb := ht b
    unfold Sign at ta tb
    dsimp [z]
    omega
  have castGap : (weight (toggle H) a : ℝ) - weight (toggle H) b = 2 := by
    exact_mod_cast gap
  have twice : (z : ℝ) = 2 * u := by
    dsimp [z]
    push_cast
    linarith only [eq a, eq b, congrArg (fun v : ℝ => v * u) castGap]
  have castEven : (z : ℝ) = 2 * ((z / 2 : ℤ) : ℝ) := by exact_mod_cast even
  exact ⟨z / 2, by linarith only [twice, castEven]⟩

theorem real_selector (D : Design H q) (hs : ∀ i, Sign (s i)) (ht : ∀ j, Sign (t j))
    (both : ∃ a b, H a a = 0 ∧ H b b = 1) (u : ℝ)
    (eq : ∀ j, (t j : ℝ) = row (toggle H) s j + (1 - (weight (toggle H) j : ℝ)) * u) :
    ∃ g : ℤ, u = (g : ℝ) ∧ Selected H s t g := by
  obtain ⟨g, rfl⟩ := real_integral D hs ht both u eq
  refine ⟨g, rfl, integer_selector D hs ht ?_⟩
  intro j
  exact_mod_cast eq j

assert_kernel_only TetraStereo.Combinatorics.ContactSelector.norm_identity
assert_kernel_only TetraStereo.Combinatorics.ContactSelector.toggled_weight
assert_kernel_only TetraStereo.Combinatorics.ContactSelector.nonzero
assert_kernel_only TetraStereo.Combinatorics.ContactSelector.scalar_sign
assert_kernel_only TetraStereo.Combinatorics.ContactSelector.common_row
assert_kernel_only TetraStereo.Combinatorics.ContactSelector.at_most_one
assert_kernel_only TetraStereo.Combinatorics.ContactSelector.integer_selector
assert_kernel_only TetraStereo.Combinatorics.ContactSelector.real_integral
assert_kernel_only TetraStereo.Combinatorics.ContactSelector.real_selector

end TetraStereo.Combinatorics.ContactSelector
