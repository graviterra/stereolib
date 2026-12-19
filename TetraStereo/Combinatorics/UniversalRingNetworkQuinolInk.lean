import TetraStereo.Combinatorics.UniversalRingNetworkQuinolAuto

/-!
# Two hydroquinone isotope patterns with identical composition

Both markings contain two ¹³C atoms. Number the ring starting at the
positive ipso carbon and proceeding onto its positive flank. The pair of
ipso carbons occupies 1,4 and the pair on the positive end occupies 2,6.
The aromatic edge label is common to both markings. Neither selects a
particular Kekulé drawing.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open Universal.Choice.Orbit Equiv Role

def labelled : Bool → Site → Bool
  | false, (_,ipso) | true, (true,flank _) => true
  | _, _ => false

/-- Vertex codes are mass numbers for carbon (12 or 13), and 1 and 8
for H and O. Edge codes 0, 1 and 4 denote absent, single and aromatic. -/
def ink (isotope : Bool) : Marking Site :=
  ⟨fun i => if labelled isotope i then 13 else if atomicNumber i = 6 then 12 else atomicNumber i,
   fun i j => if aromatic i j then 4 else if Bond i j then 1 else 0⟩

theorem ink_marks (isotope : Bool) : Marks Bond (ink isotope) := by
  cases isotope <;> unfold Marks <;> decide

def exchange : Perm Site :=
  Equiv.swap (false,ipso) (true,flank false) * Equiv.swap (true,ipso) (true,flank true)

theorem same_composition : (∀ i, (ink true).kind (exchange i) = (ink false).kind i) ∧
    (∀ k, (Finset.univ.filter (fun i => (ink k).kind i = 13)).card = 2) ∧
    (ink true).bond = (ink false).bond := by
  exact ⟨by decide,by decide,rfl⟩

private theorem underlying {k : Bool} {g : Perm Site} (h : Allowed (ink k) g) :
    g = 1 ∨ g = A ∨ g = B ∨ g = AB := by
  apply (four g).mp
  intro i j
  rw [← ink_marks k,← ink_marks k,h.2 i j]

theorem plain (g : Perm Site) :
    Allowed (ink false) g ↔ g = 1 ∨ g = A ∨ g = B ∨ g = AB := by
  refine ⟨underlying,?_⟩
  rintro (rfl|rfl|rfl|rfl) <;> unfold Allowed <;> decide

theorem coloured (g : Perm Site) : Allowed (ink true) g ↔ g = 1 ∨ g = A := by
  constructor
  · intro h
    rcases underlying h with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (h.1 (true,flank false)) (by decide)
    exact absurd (h.1 (true,flank false)) (by decide)
  rintro (rfl|rfl) <;> unfold Allowed <;> decide

assert_kernel_only ink_marks
assert_kernel_only same_composition
assert_kernel_only plain
assert_kernel_only coloured

end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
