import TetraStereo.Combinatorics.UniversalBinaryLoadMux
import TetraStereo.Combinatorics.UniversalBinaryBounds

/-!
# The endpoint selected by one update

A row can be disabled. When both bounds are present, a larger lower
bound wins. A tie selects the old bound precisely when it is strict,
which is equivalent to taking the disjunction of the two strict flags.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Load
open HexagonCage.Runtime

structure Slot where
  present : Bool
  strict : Bool
  value : Fraction

def slot (B : ℕ) (c : Cut) : Slot :=
  ⟨c.point.isSome, c.strict, literal B (c.point.getD 0)⟩

def choose (s : Bool) (a b : Slot) : Meter Slot :=
  let q := mux s a.value b.value
  ⟨⟨pick s a.present b.present, pick s a.strict b.strict, q.out⟩, 8 + q.steps⟩

theorem choose_out (s : Bool) {a b : Slot} (h : a.value.shape = b.value.shape) :
    (choose s a b).out = if s then a else b := by
  simp only [choose, pick_spec, mux_out _ h]
  cases s <;> rfl

/-- Seven gates besides the comparisons and the selector. -/
def update (enabled : Bool) (a b : Slot) : Meter Slot :=
  let lt := Fraction.lt b.value a.value
  let eq := Fraction.eq a.value b.value
  let take := enabled && a.present && (!b.present || lt.out || (eq.out && !b.strict))
  let next := choose take a b
  ⟨next.out, lt.steps + eq.steps + 7 + next.steps⟩

theorem update_out (B : ℕ) (enabled : Bool) (a b : Cut)
    (h : (slot B a).value.shape = (slot B b).value.shape) :
    (update enabled (slot B a) (slot B b)).out =
      slot B (if enabled then a.meet b else b) := by
  simp only [update, choose_out _ h]
  cases enabled with
  | false => simp
  | true =>
    obtain ⟨_|x,s⟩ := a
    · simp [slot, Cut.meet]
    obtain ⟨_|y,t⟩ := b
    · simp [slot, Cut.meet]
    have l := Fraction.lt_spec (literal_valid B y) (literal_valid B x)
    have e := Fraction.eq_spec (literal_valid B x) (literal_valid B y)
    simp only [literal_read] at l e
    rcases lt_trichotomy x y with p|p|p
    · simp [slot, Cut.meet, l, e, p, p.not_gt, p.ne]
    · subst y
      cases t <;> simp [slot, Cut.meet, l, e]
    · simp [slot, Cut.meet, l, e, p, p.not_gt, p.ne']

/-- Only the widths of these wires matter to the count. -/
def blank (B : ℕ) : Fraction := (⟨[],[],[]⟩ : Fraction).pad B

theorem blank_wide (B : ℕ) : Wide B (blank B) :=
  Fraction.pad_shape (x := ⟨[],[],[]⟩) (Nat.zero_le _)

def slotCost (B : ℕ) :=
  (Fraction.lt (blank B) (blank B)).steps + (Fraction.eq (blank B) (blank B)).steps +
    7 + (8 + 12*B)

theorem update_steps {B : ℕ} (enabled : Bool) {a b : Slot}
    (h : Wide B a.value) (k : Wide B b.value) :
    (update enabled a b).steps = slotCost B := by
  have ha := Eq.trans h (Eq.symm (blank_wide B))
  have hb := Eq.trans k (Eq.symm (blank_wide B))
  simp only [update, choose, slotCost, mux_steps h k, Fraction.lt_same hb ha,
    Fraction.eq_same ha hb]

theorem slotCost_bound (B : ℕ) : slotCost B ≤ 4500*(B+1)*(B+1) := by
  have h : (blank B).width = B :=
    Fraction.pad_width (x := ⟨[],[],[]⟩) (Nat.zero_le _)
  have u := Fraction.lt_steps (blank B) (blank B)
  have v := Fraction.eq_steps (blank B) (blank B)
  rw [h] at u v
  unfold slotCost
  linarith only [u, v, Nat.zero_le B, Nat.zero_le (B*B)]

assert_kernel_only choose_out
assert_kernel_only update_out
assert_kernel_only update_steps
assert_kernel_only slotCost_bound
end TetraStereo.Combinatorics.Universal.Binary.Load
