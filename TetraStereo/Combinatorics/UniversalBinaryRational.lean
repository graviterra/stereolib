import TetraStereo.Combinatorics.UniversalBinaryRationalProducts

/-!
# Exact rational arithmetic in a Boolean gate model

Valid operands use positive denominators. Addition, subtraction and
multiplication preserve this invariant. A comparison tests the sign of
a difference with one unsigned comparison. Widths include leading zeros.
The constants are loose uniform upper bounds. Encoding an input literal
is a specification of constant wires, outside the circuit evaluation.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Fraction
open HexagonCage.Runtime

def encode (q : ℚ) : Fraction :=
  ⟨bits q.num.toNat, bits (-q.num).toNat, bits q.den⟩

theorem encode_spec (q : ℚ) : (encode q).Valid ∧ (encode q).read = q := by
  simp only [Valid, read, encode, bits_val]
  exact ⟨Nat.pos_of_ne_zero q.den_ne_zero, quotient_parts q⟩

theorem encode_width (q : ℚ) :
    (encode q).width = max (max q.num.toNat.size (-q.num).toNat.size) q.den.size := by
  simp only [width, encode, bits_length]

def lt (x y : Fraction) := test less (minus x y)

def le (x y : Fraction) : Meter Bool :=
  let z := lt y x
  ⟨!z.out, z.steps + 1⟩

def eq (x y : Fraction) := test equal (minus x y)

variable {x y : Fraction}

theorem lt_spec (hx : x.Valid) (hy : y.Valid) :
    (lt x y).out = true ↔ x.read < y.read := by
  obtain ⟨h, e⟩ := minus_spec hx hy
  rw [lt, test_less h, e, sub_lt_zero]

theorem le_spec (hx : x.Valid) (hy : y.Valid) :
    (le x y).out = true ↔ x.read ≤ y.read := by
  simp only [le, Bool.not_eq_true', ← Bool.not_eq_true, lt_spec hy hx, not_lt]

theorem eq_spec (hx : x.Valid) (hy : y.Valid) :
    (eq x y).out = true ↔ x.read = y.read := by
  obtain ⟨h, e⟩ := minus_spec hx hy
  rw [eq, test_equal h, e, sub_eq_zero]

variable (x y : Fraction)

theorem plus_width : (plus x y).out.width ≤ x.width+y.width+2 := (plus_bounds x y).1

theorem minus_width : (minus x y).out.width ≤ x.width+y.width+2 := (minus_bounds x y).1

theorem times_width : (times x y).out.width ≤ x.width+y.width+2 := (times_bounds x y).1

theorem plus_steps : (plus x y).steps ≤ 2000*(x.width+1)*(y.width+1) := by
  apply (plus_bounds x y).2.trans
  gcongr
  decide

theorem minus_steps : (minus x y).steps ≤ 2000*(x.width+1)*(y.width+1) := by
  apply (minus_bounds x y).2.trans
  gcongr
  decide

theorem times_steps : (times x y).steps ≤ 2000*(x.width+1)*(y.width+1) := by
  apply (times_bounds x y).2.trans
  gcongr
  decide

private theorem lt_bound : (lt x y).steps ≤ 1000*(x.width+1)*(y.width+1) :=
  test_steps _ less_steps (minus_width x y) (minus_bounds x y).2

theorem lt_steps : (lt x y).steps ≤ 2000*(x.width+1)*(y.width+1) := by
  apply (lt_bound x y).trans
  gcongr
  decide

theorem le_steps : (le x y).steps ≤ 2000*(x.width+1)*(y.width+1) := by
  change (lt y x).steps + 1 ≤ _
  linarith only [lt_bound y x, Nat.zero_le x.width, Nat.zero_le y.width,
    Nat.zero_le (x.width*y.width)]

theorem eq_steps : (eq x y).steps ≤ 2000*(x.width+1)*(y.width+1) := by
  apply (test_steps _ equal_steps (minus_width x y) (minus_bounds x y).2).trans
  gcongr
  decide

assert_kernel_only encode_spec
assert_kernel_only encode_width
assert_kernel_only lt_spec
assert_kernel_only le_spec
assert_kernel_only eq_spec
assert_kernel_only plus_width
assert_kernel_only minus_width
assert_kernel_only times_width
assert_kernel_only plus_steps
assert_kernel_only minus_steps
assert_kernel_only times_steps
assert_kernel_only lt_steps
assert_kernel_only le_steps
assert_kernel_only eq_steps

end TetraStereo.Combinatorics.Universal.Binary.Fraction
