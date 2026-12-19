import TetraStereo.Combinatorics.UniversalRingNetworkGrid
import TetraStereo.Combinatorics.UniversalRingNetworkCriterion

/-! # At the four-regular centre: a Klein four vs its diagonal -/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Grid
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

open Site
def A : Perm Site := Equiv.swap a b * Equiv.swap u r
def B : Perm Site := Equiv.swap c d * Equiv.swap v s
def AB : Perm Site := A * B

def stripe : Bool → Site → Bool
  | false,a | false,b | false,c | false,d => true
  | true,a | true,c | true,u | true,v => true
  | _,_ => false

/-- Colour 2 is two squares when k is false. Switching one of the
four pairings when k is true gives the circuit a-c-u-s-b-d-r-v-a. -/
def ink (k : Bool) : Marking Site :=
  ⟨fun _ => 0,fun i j => if edge i j then
    if (stripe k i == stripe k j) != (k && !stripe false i && !stripe false j)
      then 2 else 1 else 0⟩

theorem symmetric : ∀ k i j, (ink k).bond i j = (ink k).bond j i := by decide

/-- No permutation of sites and global recoding of edge colours
takes the first marking into the second. Duplicate rows survive
every recoding, while in the second marking all rows differ. -/
theorem nonisomorphic (g : Perm Site) (f : ℕ → ℕ) :
    ¬ ∀ i j, (ink true).bond (g i) (g j) = f ((ink false).bond i j) := by
  have dup : ∀ i, (ink false).bond a i = (ink false).bond b i := by decide
  have unique : ∀ i j, (∀ l, (ink true).bond i l = (ink true).bond j l) → i = j := by decide
  intro h
  apply (g.injective.ne (show a ≠ b by decide))
  apply unique
  intro l
  obtain ⟨j,rfl⟩ := g.surjective l
  rw [h,h,dup]

theorem composition : ∀ k i, (Finset.univ.filter (fun j => (ink k).bond i j = 1)).card = 2 ∧
    (Finset.univ.filter (fun j => (ink k).bond i j = 2)).card = 2 := by decide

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
  have pair : ∀ i j, sq i j = 4 → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by decide
  have other : ∀ i j, sq i j = 16 → (i = c ∧ j = d) ∨ (i = d ∧ j = c) := by decide
  have x : ∀ i j, sq i j = 64 → sq a i = 9 → i = u ∧ j = r := by decide
  have y : ∀ i j, sq i j = 196 → sq c i = 25 → i = v ∧ j = s := by decide
  have xx : ∀ i j, sq i j = 64 → sq b i = 9 → i = r ∧ j = u := by decide
  have yy : ∀ i j, sq i j = 196 → sq d i = 25 → i = s ∧ j = v := by decide
  rcases pair _ _ (sqr a b) with ⟨l,z⟩|⟨l,z⟩
  · obtain ⟨gu,gr⟩ := x _ _ (sqr u r) (by rw [← l]; exact sqr a u)
    rcases other _ _ (sqr c d) with ⟨m,n⟩|⟨m,n⟩
    · obtain ⟨gv,gs⟩ := y _ _ (sqr v s) (by rw [← m]; exact sqr c v)
      left; ext i; cases i <;> first | exact l | exact z | exact m | exact n | exact gu | exact gv | exact gr | exact gs
    obtain ⟨gv,gs⟩ := yy _ _ (sqr v s) (by rw [← m]; exact sqr c v)
    right; right; left; ext i; cases i <;> first | exact l | exact z | exact m | exact n | exact gu | exact gv | exact gr | exact gs
  obtain ⟨gu,gr⟩ := xx _ _ (sqr u r) (by rw [← l]; exact sqr a u)
  rcases other _ _ (sqr c d) with ⟨m,n⟩|⟨m,n⟩
  · obtain ⟨gv,gs⟩ := y _ _ (sqr v s) (by rw [← m]; exact sqr c v)
    right; left; ext i; cases i <;> first | exact l | exact z | exact m | exact n | exact gu | exact gv | exact gr | exact gs
  obtain ⟨gv,gs⟩ := yy _ _ (sqr v s) (by rw [← m]; exact sqr c v)
  right; right; right; ext i; cases i <;> first | exact l | exact z | exact m | exact n | exact gu | exact gv | exact gr | exact gs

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

assert_kernel_only symmetric
assert_kernel_only nonisomorphic
assert_kernel_only composition
assert_kernel_only ink_marks
assert_kernel_only four
assert_kernel_only plain
assert_kernel_only coloured
assert_kernel_only all_candidates

end TetraStereo.Combinatorics.RingBoundary.Network.Grid
