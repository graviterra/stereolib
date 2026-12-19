import TetraStereo.Combinatorics.UniversalRingNetworkFork
import TetraStereo.Combinatorics.UniversalRingNetworkCriterion

/-! # At the six-site centre: a Klein four vs its diagonal -/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Fork
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

open Site
def A : Perm Site := Equiv.swap a b
def B : Perm Site := Equiv.swap c d
def AB : Perm Site := A * B

def special : Site → Site → Bool
  | a,c | c,a | b,d | d,b => true
  | _,_ => false

def ink (k : Bool) : Marking Site :=
  ⟨fun _ => 0,fun i j => if edge i j then if k && special i j then 2 else 1 else 0⟩

theorem ink_marks (k : Bool) : Marks Bond (ink k) := by
  intro i j
  cases k <;> cases i <;> cases j <;> decide

theorem four {g : Perm Site} (h : Preserved (table base) g) :
    g = 1 ∨ g = A ∨ g = B ∨ g = AB := by
  have s (i j : Site) : sq (g i) (g j) = sq i j := by
    have e := h i j
    rw [base_sq,base_sq] at e
    exact_mod_cast e
  have mid : ∀ i j k, sq i j = 9 → sq i k = 1 → i = u ∧ j = v := by decide
  obtain ⟨gu,gv⟩ := mid _ _ _ (s u v) (s u a)
  have pair : ∀ i j, sq i j = 4 → sq u i = 1 → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by decide
  have other : ∀ i j, sq i j = 16 → (i = c ∧ j = d) ∨ (i = d ∧ j = c) := by decide
  have ga := s u a
  rw [gu] at ga
  rcases pair _ _ (s a b) ga with ⟨l,r⟩|⟨l,r⟩ <;>
    rcases other _ _ (s c d) with ⟨x,y⟩|⟨x,y⟩
  · left; ext i; cases i <;> first | exact l | exact r | exact x | exact y | exact gu | exact gv
  · right; right; left; ext i; cases i <;> first | exact l | exact r | exact x | exact y | exact gu | exact gv
  · right; left; ext i; cases i <;> first | exact l | exact r | exact x | exact y | exact gu | exact gv
  right; right; right; ext i; cases i <;> first | exact l | exact r | exact x | exact y | exact gu | exact gv

private theorem ink_test (k : Bool) (g : Perm Site) :
    g ∈ stabilizer (ink k) (table base) ↔
      (∀ i j, (ink k).bond (g i) (g j) = (ink k).bond i j) ∧
      ∀ i j, sq (g i) (g j) = sq i j := by
  change (_ ∧ _) ∧ Preserved (table base) g ↔ _
  rw [and_iff_right (show ∀ i, (ink k).kind (g i) = (ink k).kind i from fun _ => rfl)]
  simp only [Preserved,base_sq,Nat.cast_inj]

theorem plain (g : Perm Site) : g ∈ stabilizer (ink false) (table base) ↔
    g = 1 ∨ g = A ∨ g = B ∨ g = AB := by
  refine ⟨fun h => four h.2,?_⟩
  rintro (rfl|rfl|rfl|rfl) <;> rw [ink_test] <;> decide

theorem coloured (g : Perm Site) : g ∈ stabilizer (ink true) (table base) ↔
    g = 1 ∨ g = AB := by
  constructor
  · intro h
    rcases four h.2 with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact absurd (h.1.2 a c) (by decide)
    · exact absurd (h.1.2 a c) (by decide)
    exact .inr rfl
  rintro (rfl|rfl) <;> rw [ink_test] <;> decide

theorem all_candidates (g : Perm Site) : g ∈ candidates Bond base ↔
    g = 1 ∨ g = A ∨ g = B ∨ g = AB :=
  ⟨fun h => four h.2,fun h => supported (ink_marks false) ((plain _).mpr h)⟩

assert_kernel_only ink_marks
assert_kernel_only four
assert_kernel_only plain
assert_kernel_only coloured
assert_kernel_only all_candidates

end TetraStereo.Combinatorics.RingBoundary.Network.Fork
