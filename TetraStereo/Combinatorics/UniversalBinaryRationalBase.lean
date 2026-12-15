import TetraStereo.Combinatorics.HexagonRuntimeMeter
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Positive and negative channels for a rational number

Keep two unsigned numerator words and one positive denominator. The two
numerator channels may overlap. Their cancellation costs no gates since
comparison uses the channels directly, without division or normalization.
-/
namespace TetraStereo.Combinatorics.Universal.Binary

structure Fraction where
  pos : List Bool
  neg : List Bool
  den : List Bool

namespace Fraction

def width (x : Fraction) := max (max x.pos.length x.neg.length) x.den.length

theorem pos_le (x : Fraction) : x.pos.length ≤ x.width :=
  le_trans (le_max_left ..) (le_max_left ..)

theorem neg_le (x : Fraction) : x.neg.length ≤ x.width :=
  le_trans (le_max_right ..) (le_max_left ..)

theorem den_le (x : Fraction) : x.den.length ≤ x.width := le_max_right ..

def flip (x : Fraction) : Fraction := ⟨x.neg, x.pos, x.den⟩

theorem flip_width (x : Fraction) : x.flip.width = x.width := by
  simp only [flip, width, max_comm x.neg.length x.pos.length]

def quotient (a b c : ℕ) : ℚ := ((a : ℚ) - b) / c

variable {a b c d e f : ℕ}

theorem quotient_add (hc : 0 < c) (hf : 0 < f) :
    quotient (a*f+c*d) (b*f+c*e) (c*f) = quotient a b c + quotient d e f := by
  have u : (0:ℚ) < c := by exact_mod_cast hc
  have v : (0:ℚ) < f := by exact_mod_cast hf
  unfold quotient
  push_cast
  field_simp
  ring

theorem quotient_mul (hc : 0 < c) (hf : 0 < f) :
    quotient (a*d+b*e) (a*e+b*d) (c*f) = quotient a b c * quotient d e f := by
  have u : (0:ℚ) < c := by exact_mod_cast hc
  have v : (0:ℚ) < f := by exact_mod_cast hf
  unfold quotient
  push_cast
  field_simp
  ring

theorem quotient_flip (a b c : ℕ) : quotient b a c = -quotient a b c := by
  rw [quotient, quotient, ← neg_div, neg_sub]

theorem quotient_lt (hc : 0 < c) : quotient a b c < 0 ↔ a < b := by
  have u : (0:ℚ) < c := by exact_mod_cast hc
  rw [quotient, div_lt_iff₀ u, zero_mul, sub_lt_zero]
  norm_cast

theorem quotient_eq (hc : 0 < c) : quotient a b c = 0 ↔ a = b := by
  have u : (0:ℚ) < c := by exact_mod_cast hc
  rw [quotient, div_eq_iff u.ne', zero_mul, sub_eq_zero]
  norm_cast

theorem area (s t : ℕ) : s+t+1 ≤ (s+1)*(t+1) := by
  linarith only [Nat.zero_le (s*t)]

assert_kernel_only quotient_add
assert_kernel_only quotient_mul
assert_kernel_only quotient_flip
assert_kernel_only quotient_lt
assert_kernel_only quotient_eq
assert_kernel_only area

end Fraction
end TetraStereo.Combinatorics.Universal.Binary
