import TetraStereo.Combinatorics.UniversalBinaryLoadSlot

/-!
# One clock per interval for one measurement key

A row contains one enable wire and two unmodified endpoints. An upper
bound is negated by exchanging the two numerator channels before the
lower-bound selector. The state stores this sign reversal until output.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Load
open HexagonCage.Runtime UniversalCarbon UniversalStereo

structure Row where
  enabled : Bool
  lower : Slot
  upper : Slot

def raw (B : ℕ) (enabled : Bool) (b : Band) : Row :=
  ⟨enabled, slot B (lo b), slot B ⟨b.upper, b.openRight⟩⟩

def state (B : ℕ) (active : Bool) (b : Band) : Row :=
  ⟨active, slot B (lo b), slot B (hi b)⟩

def opposite (s : Slot) : Slot := {s with value := s.value.flip}

theorem opposite_upper (B : ℕ) (b : Band) :
    opposite (slot B ⟨b.upper, b.openRight⟩) = slot B (hi b) := by
  obtain ⟨_,_|u,_,_⟩ := b <;> simp [slot, opposite, hi, literal_flip]

theorem restore_upper (B : ℕ) (b : Band) :
    (slot B (hi b)).value.flip = literal B (b.upper.getD 0) := by
  obtain ⟨_,_|u,_,_⟩ := b <;> simp [slot, hi, literal_flip]

def tick (r z : Row) : Meter Row :=
  let l := update r.enabled r.lower z.lower
  let u := update r.enabled (opposite r.upper) z.upper
  ⟨⟨r.enabled || z.enabled, l.out, u.out⟩, l.steps + u.steps + 1⟩

def Capped (B : ℕ) (b : Band) :=
  (Fraction.encode (b.lower.getD 0)).width ≤ B ∧
  (Fraction.encode (b.upper.getD 0)).width ≤ B

variable {B : ℕ} {a b : Band}

theorem Capped.lo_wide (h : Capped B a) : Wide B (slot B (lo a)).value :=
  literal_wide h.1

theorem Capped.hi_wide (h : Capped B a) : Wide B (slot B (hi a)).value := by
  rw [← opposite_upper]
  exact (literal_wide h.2).flip

theorem hi_intersect (a b : Band) :
    hi (intersect a b) = (hi a).meet (hi b) := by
  unfold intersect
  generalize (hi a).meet (hi b) = u
  obtain ⟨_|x,t⟩ := u <;> simp [hi]

theorem tick_out (enabled active : Bool) (ha : Capped B a) (hb : Capped B b) :
    (tick (raw B enabled a) (state B active b)).out =
      if enabled then state B true (intersect a b) else state B active b := by
  have hl := Eq.trans ha.lo_wide (Eq.symm hb.lo_wide)
  have hu := Eq.trans ha.hi_wide (Eq.symm hb.hi_wide)
  simp only [tick, raw, state, opposite_upper, update_out _ _ _ _ hl,
    update_out _ _ _ _ hu, hi_intersect]
  cases enabled <;> rfl

theorem tick_steps (enabled active : Bool) (ha : Capped B a) (hb : Capped B b) :
    (tick (raw B enabled a) (state B active b)).steps = 2 * slotCost B + 1 := by
  simp only [tick, raw, state, opposite_upper, update_steps _ ha.lo_wide hb.lo_wide,
    update_steps _ ha.hi_wide hb.hi_wide, two_mul]

def scan (B : ℕ) : List Row → Meter Row
  | [] => ⟨state B false {}, 0⟩
  | r :: rs =>
    let z := scan B rs
    let v := tick r z.out
    ⟨v.out, z.steps + v.steps⟩

assert_kernel_only opposite_upper
assert_kernel_only restore_upper
assert_kernel_only tick_out
assert_kernel_only tick_steps
end TetraStereo.Combinatorics.Universal.Binary.Load
