import Std

/-! Number of distinct atoms that must be marked to put exactly one marked
carrier at each end of a double bond. This counts direct marks at the carrier
atoms. A remote isotope can distinguish unmarked carriers through their paths. -/

namespace TetraStereo.Combinatorics.AlkeneIsotopeCover

universe u
variable {α : Type u} {a b c d : α}

/-- Exactly one carrier at an end bears a mark. -/
def SelectsOne (marks : List α) (a b : α) : Prop :=
  (a ∈ marks ∧ b ∉ marks) ∨ (b ∈ marks ∧ a ∉ marks)

def Covers (marks : List α) (a b c d : α) : Prop :=
  SelectsOne marks a b ∧ SelectsOne marks c d

def ShareCarrier (a b c d : α) : Prop :=
  a = c ∨ a = d ∨ b = c ∨ b = d

private theorem singleton_selects_one (hab : a ≠ b) (x : α) :
    SelectsOne [x] a b ↔ a = x ∨ b = x := by
  simp only [SelectsOne, List.mem_singleton]
  grind

/-- A shared carrier is necessary and sufficient for one mark. -/
theorem one_mark_iff (hab : a ≠ b) (hcd : c ≠ d) :
    (∃ x, Covers [x] a b c d) ↔ ShareCarrier a b c d := by
  simp only [Covers, singleton_selects_one hab, singleton_selects_one hcd, ShareCarrier]
  constructor
  · rintro ⟨x, hx, hy⟩
    grind
  · rintro (h | h | h | h)
    · exact ⟨a, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨a, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨b, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨b, Or.inr rfl, Or.inr h.symm⟩

/-- When the pairs are disjoint, marking their first carriers works. -/
theorem disjoint_cover (hab : a ≠ b) (hcd : c ≠ d)
    (disjoint : ¬ ShareCarrier a b c d) : Covers [a, c] a b c d := by
  unfold ShareCarrier at disjoint
  simp only [Covers, SelectsOne, List.mem_cons, List.not_mem_nil]
  grind

/-- At most two distinct marks suffice, even if atoms are shared across ends. -/
theorem at_most_two (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ marks : List α, marks.Nodup ∧ marks.length ≤ 2 ∧ Covers marks a b c d := by
  by_cases h : ShareCarrier a b c d
  · obtain ⟨x, hx⟩ := (one_mark_iff hab hcd).2 h
    exact ⟨[x], by simp, by simp, hx⟩
  · have hac : a ≠ c := fun e => h (Or.inl e)
    exact ⟨[a, c], by simp [hac], by simp, disjoint_cover hab hcd h⟩

/-- With disjoint carrier pairs every direct cover needs at least two marks. -/
theorem two_necessary_of_disjoint (hab : a ≠ b) (hcd : c ≠ d)
    (disjoint : ¬ ShareCarrier a b c d) {marks : List α}
    (cover : Covers marks a b c d) : 2 ≤ marks.length := by
  cases marks with
  | nil => simp [Covers, SelectsOne] at cover
  | cons x xs =>
    cases xs with
    | nil => exact False.elim (disjoint ((one_mark_iff hab hcd).1 ⟨x, cover⟩))
    | cons y ys => simp

/-- For a two-by-two alkene matching, testing any one corresponding pair under
an end exchange gives the same letter as testing the senior pair, provided
the end exchange transports the strict priority winners. This does not assert
that strict winners exist. Each Boolean-valued permutation maps left slots
to right slots; geometric equality means that the two slots are on the same
side. -/
theorem corresponding_pair_iff_senior_pair (exchange matching : Bool → Bool)
    (exchangeDistinct : exchange false ≠ exchange true)
    (matchingDistinct : matching false ≠ matching true)
    (seniorLeft seniorRight observed : Bool)
    (transport : exchange seniorLeft = seniorRight) :
    matching observed = exchange observed ↔ matching seniorLeft = seniorRight := by
  subst seniorRight
  cases seniorLeft <;> cases observed <;>
    cases h₁ : exchange false <;> cases h₂ : exchange true <;>
    cases h₃ : matching false <;> cases h₄ : matching true <;> simp_all

end TetraStereo.Combinatorics.AlkeneIsotopeCover
