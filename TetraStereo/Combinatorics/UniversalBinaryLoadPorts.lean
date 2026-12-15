import TetraStereo.Combinatorics.UniversalBinaryLoadState
import TetraStereo.Combinatorics.UniversalBinaryPorts

/-!
# Publish the five rational pins of one interval

The activity flag drives a single selector. The strictness and presence
flags of each endpoint drive two more. Every selector routes padded
constant wires. Endpoint values use the selected channels directly.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Load
open HexagonCage.Runtime UniversalCarbon UniversalStereo

def binary (B : ℕ) (s : Bool) := mux s (literal B 1) (literal B 0)

def ternary (B : ℕ) (s : Slot) : Meter Fraction :=
  let sign := mux s.strict (literal B (-1)) (literal B 1)
  let status := mux s.present sign.out (literal B 0)
  ⟨status.out, sign.steps + status.steps⟩

def publish (B : ℕ) (z : Row) : Meter (Port → Fraction) :=
  let a := binary B z.enabled
  let l := ternary B z.lower
  let u := ternary B z.upper
  let ports : Port → Fraction
    | .active => a.out
    | .mode false => l.out
    | .mode true => u.out
    | .value false => z.lower.value
    | .value true => z.upper.value.flip
  ⟨ports, a.steps + l.steps + u.steps⟩

variable {B : ℕ}

private theorem zero_wide (h : 1 ≤ B) : Wide B (literal B 0) :=
  literal_wide (le_trans (by decide : (Fraction.encode 0).width ≤ 1) h)

private theorem unit_wide (h : 1 ≤ B) : Wide B (literal B 1) :=
  literal_wide (le_trans (by decide : (Fraction.encode 1).width ≤ 1) h)

private theorem neg_wide (h : 1 ≤ B) : Wide B (literal B (-1)) :=
  literal_wide (le_trans (by decide : (Fraction.encode (-1)).width ≤ 1) h)

theorem binary_out (h : 1 ≤ B) (s : Bool) :
    (binary B s).out = literal B (if s then 1 else 0) := by
  rw [binary, mux_out s (Eq.trans (unit_wide h) (Eq.symm (zero_wide h)))]
  cases s <;> rfl

private theorem signed_out (h : 1 ≤ B) (s : Bool) :
    (mux s (literal B (-1)) (literal B 1)).out = literal B (if s then -1 else 1) := by
  rw [mux_out s (Eq.trans (neg_wide h) (Eq.symm (unit_wide h)))]
  cases s <;> rfl

private theorem signed_wide (h : 1 ≤ B) (s : Bool) :
    Wide B (mux s (literal B (-1)) (literal B 1)).out := by
  rw [signed_out h]
  cases s
  · exact unit_wide h
  exact neg_wide h

theorem ternary_out (h : 1 ≤ B) (c : Cut) :
    (ternary B (slot B c)).out = literal B (mode c.point c.strict) := by
  have e := Eq.trans (signed_wide h c.strict) (Eq.symm (zero_wide h))
  simp only [ternary, slot, mode, mux_out _ e]
  rw [signed_out h]
  cases c.point.isSome <;> rfl

theorem ternary_steps (h : 1 ≤ B) (s : Slot) : (ternary B s).steps = 24*B := by
  simp only [ternary, mux_steps (neg_wide h) (unit_wide h),
    mux_steps (signed_wide h s.strict) (zero_wide h)]
  omega

theorem publish_steps (h : 1 ≤ B) (z : Row) : (publish B z).steps = 60*B := by
  simp only [publish, ternary_steps h, binary, mux_steps (unit_wide h) (zero_wide h)]
  omega

theorem publish_out (h : 1 ≤ B) (bs : List Band) (p : Port) :
    (publish B (state B (!bs.isEmpty) (tight bs))).out p = literal B (entry bs p) := by
  cases p with
  | active =>
    simp only [publish, state, binary_out h, entry]
    cases bs.isEmpty <;> rfl
  | mode u =>
    cases u
    · exact ternary_out h (lo (tight bs))
    change (ternary B (slot B (hi (tight bs)))).out = _
    rw [ternary_out h]
    simp only [entry, mode, hi, Option.isSome_map]
  | value u =>
    cases u
    · rfl
    exact restore_upper B (tight bs)

assert_kernel_only binary_out
assert_kernel_only ternary_out
assert_kernel_only publish_steps
assert_kernel_only publish_out
end TetraStereo.Combinatorics.Universal.Binary.Load
