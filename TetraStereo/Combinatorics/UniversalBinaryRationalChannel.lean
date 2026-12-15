import TetraStereo.Combinatorics.UniversalBinaryRationalBase
import TetraStereo.Combinatorics.UniversalBinaryWordBase

/-!
# Rational interpretation and the sign of a channel difference

A nonzero denominator is the only representation invariant. All three
channels may use different widths, including empty zero channels.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Fraction
open HexagonCage.Runtime

def Valid (x : Fraction) : Prop := 0 < val x.den
def read (x : Fraction) : ℚ := quotient (val x.pos) (val x.neg) (val x.den)

theorem flip_valid {x : Fraction} (h : x.Valid) : x.flip.Valid := h

theorem flip_read (x : Fraction) : x.flip.read = -x.read :=
  quotient_flip _ _ _

/-- Wire a comparison to the two numerator channels of an earlier result. -/
def test (g : Word → Word → Meter Bool) (r : Meter Fraction) : Meter Bool :=
  let z := g r.out.pos r.out.neg
  ⟨z.out, r.steps + z.steps⟩

theorem test_less {r : Meter Fraction} (h : r.out.Valid) :
    (test less r).out = true ↔ r.out.read < 0 :=
  (less_iff _ _).trans (quotient_lt h).symm

theorem test_equal {r : Meter Fraction} (h : r.out.Valid) :
    (test equal r).out = true ↔ r.out.read = 0 :=
  (equal_iff _ _).trans (quotient_eq h).symm

theorem test_steps {g : Word → Word → Meter Bool} (r : Meter Fraction)
    (hg : ∀ a b : Word, (g a b).steps ≤ 20*(a.length + b.length + 1))
    {s t : ℕ} (h : r.out.width ≤ s+t+2) (k : r.steps ≤ 400*(s+1)*(t+1)) :
    (test g r).steps ≤ 1000*(s+1)*(t+1) := by
  change r.steps + (g r.out.pos r.out.neg).steps ≤ _
  linarith only [k, hg r.out.pos r.out.neg, h, pos_le r.out, neg_le r.out,
    area s t, Nat.zero_le s, Nat.zero_le t]

/-- The bit representation of a signed integer uses its positive and negative parts. -/
theorem quotient_parts (q : ℚ) : quotient q.num.toNat (-q.num).toNat q.den = q := by
  have eq : (q.num.toNat : ℚ) - (-q.num).toNat = q.num := by
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  rw [quotient, eq, q.num_div_den]

assert_kernel_only flip_read
assert_kernel_only test_less
assert_kernel_only test_equal
assert_kernel_only test_steps
assert_kernel_only quotient_parts

end TetraStereo.Combinatorics.Universal.Binary.Fraction
