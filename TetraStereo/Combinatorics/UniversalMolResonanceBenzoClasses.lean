import TetraStereo.Combinatorics.UniversalMolResonanceBenzoData

/-!
# Counting common strings without generating the spin table

A label is constant on the two sets of generating identifications.
The retraction checks give a converse, that every admissible colouring
factors through the labels. This certifies the exact classes.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
open Equiv Finset Triple
abbrev Site := Fin 14

structure Components (A B C : Perm Site) (n : ℕ) where
  label : Site → Fin n
  rep : Fin n → Site
  onto : ∀ j, label (rep j) = j
  edge : ∀ i, label (A i) = label (C i) ∧ label (A i) = label (B i)
  spans : ∀ (z : Site → Bool), z ∘ A = z ∘ C → z ∘ A = z ∘ B →
    ∀ i, z i = z (rep (label i))

variable {A B C : Perm Site} {n : ℕ}

def strings (c : Components A B C n) :
    {z : Site → Bool // z ∘ A = z ∘ C ∧ z ∘ A = z ∘ B} ≃ (Fin n → Bool) where
  toFun z := z.val ∘ c.rep
  invFun f := ⟨f ∘ c.label,funext fun i => congrArg f (c.edge i).1,
    funext fun i => congrArg f (c.edge i).2⟩
  left_inv z := Subtype.ext (funext fun i => (c.spans z.val z.property.1 z.property.2 i).symm)
  right_inv f := funext fun i => congrArg f (c.onto i)

theorem count (c : Components A B C n) : number A B C = 2^n := by
  rw [number,← Fintype.card_subtype,Fintype.card_congr (strings c)]
  simp

def sizes (c : Components A B C n) :=
  (List.finRange n).map fun j => ((List.finRange 14).filter fun i => c.label i == j).length

assert_kernel_only strings
assert_kernel_only count
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
