import TetraStereo.Combinatorics.PendantIsotopeRow

/-! # Binary isotope transfer at a two-child auxiliary comparison

Both branches have the same isotope placement and the same strict recursive
child order (first, second). Their auxiliary priority classes may differ.
The remaining attached hydrogen is junior and has no auxiliary descriptor.
-/
namespace TetraStereo.Combinatorics.LateIsotopeFork

open PendantIsotopeRow

inductive Placement where
  | uniform | firstHeavy | secondHeavy
  deriving DecidableEq

def carbonOrder (p : Placement) (a b c d : Nat) : Ordering :=
  match p with
  | .uniform => stagedOrder [a,b] [c,d]
  | .firstHeavy => compare [a,b] [c,d]
  | .secondHeavy => compare [b,a] [d,c]

def Preserves (p : Placement) (k : Nat) : Prop :=
  ∀ a b c d : Nat, a < k → b < k → c < k → d < k →
    carbonOrder p a b c d = stagedOrder [a,b] [c,d]

/-- Exact guarantee for all assignments of auxiliary classes to the two rows. -/
theorem preserves_iff (p : Placement) (k : Nat) :
    Preserves p k ↔ p = .uniform ∨ (p = .firstHeavy ∧ k ≤ 2) ∨ k ≤ 1 := by
  cases p with
  | uniform => simp [Preserves, carbonOrder]
  | firstHeavy =>
    constructor
    · intro h
      by_cases hk : k ≤ 2
      · exact Or.inr (Or.inl ⟨rfl, hk⟩)
      · have bad := h 1 0 0 2 (by omega) (by omega) (by omega) (by omega)
        have flip : carbonOrder .firstHeavy 1 0 0 2 ≠ stagedOrder [1,0] [0,2] := by decide
        exact False.elim (flip bad)
    · intro h a b c d ha hb hc hd
      have hk : k ≤ 2 := by
        simp at h
        omega
      apply Eq.symm
      apply two_binary_children (width := 2) (k := k) (by decide) hk
      · rfl
      · simp
      · simp_all
      · simp_all
  | secondHeavy =>
    constructor
    · intro h
      by_cases hk : k ≤ 1
      · exact Or.inr (Or.inr hk)
      · have bad := h 1 0 0 1 (by omega) (by omega) (by omega) (by omega)
        have flip : carbonOrder .secondHeavy 1 0 0 1 ≠ stagedOrder [1,0] [0,1] := by decide
        exact False.elim (flip bad)
    · intro h a b c d ha hb hc hd
      have hk : k ≤ 1 := by simpa using h
      have h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
      decide

end TetraStereo.Combinatorics.LateIsotopeFork
