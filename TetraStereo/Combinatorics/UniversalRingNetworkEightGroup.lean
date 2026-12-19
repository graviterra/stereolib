import TetraStereo.Combinatorics.UniversalRingNetworkEight
import TetraStereo.Combinatorics.UniversalRingNetworkCriterion

/-! # At the braced eight-site centre: a Klein four vs its diagonal -/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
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

set_option maxHeartbeats 800000 in
theorem four {g : Perm Site} (h : Preserved (table base) g) :
    g = 1 ∨ g = A ∨ g = B ∨ g = AB := by
  have sqr (i j : Site) : sq (g i) (g j) = sq i j := by
    have e := h i j
    rw [base_sq,base_sq] at e
    exact_mod_cast e
  have mid : ∀ i j k, sq i j = 9 → sq k j = 25 → i = u ∧ j = v ∧ k = s := by decide
  obtain ⟨gu,gv,gs⟩ := mid _ _ _ (sqr u v) (sqr s v)
  have low : ∀ i, sq s i = 1 → i = r := by decide
  have gr := low (g r) (by rw [← gs]; exact sqr s r)
  have pair : ∀ i j, sq i j = 4 → sq u i = 1 → sq u j = 1 →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by decide
  have other : ∀ i j, sq i j = 16 → sq u i = 13 → sq u j = 13 →
      (i = c ∧ j = d) ∨ (i = d ∧ j = c) := by decide
  have row (i : Site) : sq u (g i) = sq u i := by
    simpa only [gu] using sqr u i
  rcases pair _ _ (sqr a b) (row a) (row b) with ⟨l,z⟩|⟨l,z⟩ <;>
    rcases other _ _ (sqr c d) (row c) (row d) with ⟨x,y⟩|⟨x,y⟩
  · left; ext i; cases i <;> first | exact l | exact z | exact x | exact y | exact gu | exact gv | exact gr | exact gs
  · right; right; left; ext i; cases i <;> first | exact l | exact z | exact x | exact y | exact gu | exact gv | exact gr | exact gs
  · right; left; ext i; cases i <;> first | exact l | exact z | exact x | exact y | exact gu | exact gv | exact gr | exact gs
  right; right; right; ext i; cases i <;> first | exact l | exact z | exact x | exact y | exact gu | exact gv | exact gr | exact gs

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

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
