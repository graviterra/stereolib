import TetraStereo.Combinatorics.HexagonFrame

/-!
# Local hydrogen screens in an arbitrary tetrahedral frame

Carbon positions are measured in units of the carbon bond length. A
hydrogen is a point indexed by its parent carbon. Squared contact gaps
are measured in square picometres. Carbon edges are unit pairs. The
screens explicitly exempt parent bonds and same-parent hydrogen pairs.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

def gap (p q : V) : ℝ := ‖(154:ℝ) • (p-q)‖ ^ 2

def tip (p r : V) := p + (109/154:ℝ) • r

def Filled (C : V → Prop) (H : V → V → Prop) (p r : V) : Prop :=
  C (p+r) ∨ H p (tip p r)

/-- Occupancy on both remaining rays of any pair of carbon bonds.
The local criterion has no order on the two remaining rays. -/
def Saturated (C : V → Prop) (H : V → V → Prop) : Prop :=
  ∀ {p x y r : V}, C p → C x → C y → Tetra (x-p) (y-p) r → Filled C H p r

/-- Only the restrictions used by the forcing argument are required.
The point sets may contain further sites and need not be finite. -/
structure Screen (C : V → Prop) (H : V → V → Prop) (cc ch hh : ℝ) : Prop where
  filled : Saturated C H
  carbon : ∀ {p q : V}, C p → C q →
    gap p q = 0 ∨ gap p q = 23716 ∨ cc < gap p q
  mixed : ∀ {p x q : V}, H p x → C q → gap x q = 11881 ∨ ch < gap x q
  hydrogen : ∀ {p x q y : V}, H p x → H q y → p ≠ q → hh < gap x y

abbrev Base (C : V → Prop) (H : V → V → Prop) := Screen C H 23716 30361 33856
abbrev Strong (C : V → Prop) (H : V → V → Prop) :=
  Screen C H 28224 34596 (996872/27)

/-- A normal-form two-edge overlap, with origin O at the shared middle
site. The Booleans indicate the two boat choices. -/
structure Pair (C : V → Prop) (O a b c : V) (i j : Bool) : Prop where
  X : C O
  A : C (O+a)
  B : C (O+b)
  U : C (O+(a-c))
  C₁ : C (O+distal a b c i)
  V₁ : C (O+(b-c))
  W : C (O+(a-fourth a b c))
  D : C (O+distal a b (fourth a b c) j)
  Y : C (O+(b-fourth a b c))

variable {C : V → Prop} {H : V → V → Prop} {cc ch hh : ℝ}

theorem strong_base (G : Strong C H) : Base C H := by
  refine ⟨G.filled, ?_, ?_, ?_⟩
  · intro p q hp hq
    rcases G.carbon hp hq with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (lt_trans (by norm_num : (23716:ℝ) < 28224) h))
  · intro p x q hx hq
    rcases G.mixed hx hq with h|h
    · exact .inl h
    exact .inr (lt_trans (by norm_num : (30361:ℝ) < 34596) h)
  · intro p x q y hx hy he
    exact lt_trans (by norm_num : (33856:ℝ) < 996872/27) (G.hydrogen hx hy he)

theorem force_pair (G : Screen C H cc ch hh) {p q r s : V}
    (hx : Filled C H p r) (hy : Filled C H q s) (he : p ≠ q)
    (h₁ : gap (tip p r) (tip q s) ≤ hh)
    (h₂ : gap (tip p r) (q+s) ≤ ch) (h₂' : gap (tip p r) (q+s) ≠ 11881)
    (h₃ : gap (tip q s) (p+r) ≤ ch) (h₃' : gap (tip q s) (p+r) ≠ 11881) :
    C (p+r) ∧ C (q+s) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact ⟨hx,hy⟩
  · exact ((G.mixed hy hx).elim h₃' (not_lt.mpr h₃)).elim
  · exact ((G.mixed hx hy).elim h₂' (not_lt.mpr h₂)).elim
  · exact (not_lt.mpr h₁ (G.hydrogen hx hy he)).elim

assert_kernel_only strong_base
assert_kernel_only force_pair

end
end TetraStereo.Combinatorics.HexagonHydrogen
