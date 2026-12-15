import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import TetraStereo.KernelOnly

/-! # Three compatible binary centers

A center contributes a position and an offset. The compatibility test
also uses a spin bit, shared when two centers come from the same section.
At the sum of three positions the common response cancels. This file
starts at the binary test, after reduction of the integer congruences.
-/

namespace TetraStereo.Combinatorics.ContactPortCenters

abbrev Word (I : Type*) := I → ZMod 2

structure Center (I : Type*) where
  c : Word I
  b : Word I

variable {I : Type*} [Fintype I]

def dot (x y : Word I) : ZMod 2 := ∑ i, x i * y i

def parity (x : Word I) : ZMod 2 := dot x (fun _ => 1)

def compatible (x : Center I) (y g : Word I) (z : ZMod 2) : Prop :=
  dot (y + x.c) (g + x.b + fun _ => z) = 0

def cross (x w : Center I) : ZMod 2 := dot x.c w.b + dot w.c x.b

private theorem dot_add_left (a b v : Word I) :
    dot (a + b) v = dot a v + dot b v := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dot_add_right (v a b : Word I) :
    dot v (a + b) = dot v a + dot v b := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_spin (a : Word I) (z : ZMod 2) :
    dot a (fun _ => z) = z * parity a := by
  simp only [dot, parity, mul_one, Finset.sum_mul, mul_comm z]

private theorem parity_add (a b : Word I) :
    parity (a + b) = parity a + parity b :=
  dot_add_left _ _ _

variable {x₁ x₂ x₃ : Center I} {y g : Word I} {z₁ z₂ z₃ : ZMod 2}

/-- Separate the unknown response from the contribution of the spin bit. -/
theorem offset {x : Center I} {z : ZMod 2} (h : compatible x y g z) :
    dot (y + x.c) x.b = dot (y + x.c) g + z * (parity y + parity x.c) := by
  unfold compatible at h
  rw [dot_add_right, dot_add_right, dot_spin, parity_add] at h
  exact (show ∀ a b c : ZMod 2, a + b + c = 0 → b = a + c by decide) _ _ _ h

/-- A common response contributes zero at the sum of the three positions. -/
theorem response_cancels (a b c g : Word I) (hy : y = a + b + c) :
    dot (y + a) g + dot (y + b) g + dot (y + c) g = 0 := by
  rw [← dot_add_left, ← dot_add_left, hy]
  have vanish : (a + b + c + a) + (a + b + c + b) + (a + b + c + c) = 0 := by
    funext i
    exact (show ∀ p q r : ZMod 2,
      (p + q + r + p) + (p + q + r + q) + (p + q + r + r) = 0 by decide) (a i) (b i) (c i)
  rw [vanish]
  simp [dot]

/-- Summing the three tests removes the response and all diagonal terms. -/
theorem triple (hy : y = x₁.c + x₂.c + x₃.c)
    (h₁ : compatible x₁ y g z₁) (h₂ : compatible x₂ y g z₂)
    (h₃ : compatible x₃ y g z₃) :
    cross x₁ x₂ + cross x₁ x₃ + cross x₂ x₃ =
      z₁ * (parity y + parity x₁.c) + z₂ * (parity y + parity x₂.c) +
        z₃ * (parity y + parity x₃.c) := by
  have shifts : y + x₁.c = x₂.c + x₃.c ∧ y + x₂.c = x₁.c + x₃.c ∧
      y + x₃.c = x₁.c + x₂.c := by
    rw [hy]
    refine ⟨?_, ?_, ?_⟩
    · funext i
      exact (show ∀ a b c : ZMod 2, a + b + c + a = b + c by decide) _ _ _
    · funext i
      exact (show ∀ a b c : ZMod 2, a + b + c + b = a + c by decide) _ _ _
    · funext i
      exact (show ∀ a b c : ZMod 2, a + b + c + c = a + b by decide) _ _ _
  calc
    _ = dot (y + x₁.c) x₁.b + dot (y + x₂.c) x₂.b + dot (y + x₃.c) x₃.b := by
      rw [shifts.1, shifts.2.1, shifts.2.2]
      simp only [dot_add_left, cross]
      ac_rfl
    _ = (dot (y + x₁.c) g + dot (y + x₂.c) g + dot (y + x₃.c) g) +
        (z₁ * (parity y + parity x₁.c) + z₂ * (parity y + parity x₂.c) +
          z₃ * (parity y + parity x₃.c)) := by
      rw [offset h₁, offset h₂, offset h₃]
      ac_rfl
    _ = _ := by rw [response_cancels _ _ _ g hy, zero_add]

/-- The opposite parity of the third center relative to the input follows
from the parity difference of the first two positions. -/
theorem opposite_third (hy : y = x₁.c + x₂.c + x₃.c)
    (hne : parity x₁.c ≠ parity x₂.c) : parity y ≠ parity x₃.c := by
  rw [hy, parity_add, parity_add]
  exact (show ∀ a b c : ZMod 2, a ≠ b → a + b + c ≠ c by decide) _ _ _ hne

/-- Two variants with opposite position parities share a section spin.
The triple then fixes the relative spin between sections. -/
theorem relative_spin (hy : y = x₁.c + x₂.c + x₃.c)
    (hne : parity x₁.c ≠ parity x₂.c)
    (h₁ : compatible x₁ y g z₁) (h₂ : compatible x₂ y g z₁)
    (h₃ : compatible x₃ y g z₃) :
    cross x₁ x₂ + cross x₁ x₃ + cross x₂ x₃ = z₁ + z₃ := by
  rw [triple hy h₁ h₂ h₃, ← mul_add]
  have pair : parity y + parity x₁.c + (parity y + parity x₂.c) = 1 :=
    (show ∀ a b c : ZMod 2, a ≠ b → c + a + (c + b) = 1 by decide) _ _ _ hne
  have last : parity y + parity x₃.c = 1 :=
    (show ∀ a b : ZMod 2, a ≠ b → a + b = 1 by decide) _ _ (opposite_third hy hne)
  rw [pair, last, mul_one, mul_one]

/-- Changing the relative spin obstructs the same three centers even if a
different common response may be chosen at the second spin pattern. -/
theorem spin_obstruction (hy : y = x₁.c + x₂.c + x₃.c)
    (hne : parity x₁.c ≠ parity x₂.c)
    (h₁ : compatible x₁ y g z₁) (h₂ : compatible x₂ y g z₁)
    (h₃ : compatible x₃ y g z₃) {s t : ZMod 2} (flip : z₁ + z₃ ≠ s + t) :
    ¬ ∃ g', compatible x₁ y g' s ∧ compatible x₂ y g' s ∧ compatible x₃ y g' t := by
  rintro ⟨g', k₁, k₂, k₃⟩
  exact flip ((relative_spin hy hne h₁ h₂ h₃).symm.trans (relative_spin hy hne k₁ k₂ k₃))

end TetraStereo.Combinatorics.ContactPortCenters

assert_kernel_only TetraStereo.Combinatorics.ContactPortCenters.offset
assert_kernel_only TetraStereo.Combinatorics.ContactPortCenters.response_cancels
assert_kernel_only TetraStereo.Combinatorics.ContactPortCenters.triple
assert_kernel_only TetraStereo.Combinatorics.ContactPortCenters.opposite_third
assert_kernel_only TetraStereo.Combinatorics.ContactPortCenters.relative_spin
assert_kernel_only TetraStereo.Combinatorics.ContactPortCenters.spin_obstruction
