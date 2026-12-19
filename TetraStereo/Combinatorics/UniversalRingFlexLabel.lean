import TetraStereo.Combinatorics.UniversalRingFlexFour
import TetraStereo.Combinatorics.UniversalRingFlexMotion

/-!
# Which vertex labels reveal the invisible extension?

Labels are arbitrary natural numbers. The complete classification depends
only on their equality partition. All four ring edges stay fixed.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex.Four
open Universal.Choice.Orbit Equiv Obstruction HexagonStrip Filter Topology Set
noncomputable section

def colour (b : Bool) (s : I → ℕ) : Marking I := { mark b with kind := s }

/-- Exactly two classes, each consisting of a pair of neighbours. -/
def Paired (s : I → ℕ) :=
  s 0 ≠ s 2 ∧ ((s 0 = s 1 ∧ s 2 = s 3) ∨ (s 0 = s 3 ∧ s 1 = s 2))

def keeps (b : Bool) (k : I) (s : I → ℕ) := ∀ i, s (step b k i) = s i

theorem kept (b : Bool) (s : I → ℕ) (g : Perm I) :
    Allowed (colour b s) g ↔ ∃ k, g = shift b k ∧ keeps b k s := by
  constructor
  · intro a
    have orig : Allowed (mark b) g := ⟨fun _ => rfl,a.2⟩
    have same : ∀ i, s (g i) = s i := a.1
    rw [normal orig] at same
    exact ⟨_,normal orig,same⟩
  rintro ⟨k,rfl,t⟩
  exact ⟨t,(allowed_shift b k).2⟩

private theorem two {α : Type} (a b c d : α) : ![a,b,c,d] (2 : Fin 4) = c := rfl
private theorem three {α : Type} (a b c d : α) : ![a,b,c,d] (3 : Fin 4) = d := rfl

theorem labels (s : I → ℕ) :
    (¬ Paired s → ∀ k, keeps true k s ↔ keeps false k s) ∧
    (Paired s → (∀ k, keeps true k s → k = 0) ∧
      (keeps false 1 s ∨ keeps false 3 s)) := by
  have e (b : Bool) (k : I) : keeps b k s ↔
      s (step b k 0) = s 0 ∧ s (step b k 1) = s 1 ∧
      s (step b k 2) = s 2 ∧ s (step b k 3) = s 3 := by
    constructor
    · intro h; exact ⟨h 0,h 1,h 2,h 3⟩
    rintro ⟨a,b',c,d⟩ i
    fin_cases i <;> assumption
  have steps : ∀ k i, step true k i =
      ![![0,1,2,3], ![1,2,3,0], ![2,3,0,1], ![3,0,1,2]] k i := by decide
  have bits : ∀ k i, step false k i =
      ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] k i := by decide
  simp only [Paired,e,steps,bits]
  constructor
  · intro h k
    fin_cases k <;> norm_num [two,three] <;> grind
  intro h
  constructor
  · intro k
    fin_cases k <;> norm_num [two,three] <;> grind
  change (s 1 = s 0 ∧ s 0 = s 1 ∧ s 3 = s 2 ∧ s 2 = s 3) ∨
    (s 3 = s 0 ∧ s 2 = s 1 ∧ s 1 = s 2 ∧ s 0 = s 3)
  grind

theorem indistinguishable {s : I → ℕ} (no : ¬ Paired s) {D : Table I} (h : Equilateral D) :
    orbit (colour true s) D = orbit (colour false s) D := by
  ext E
  constructor
  · rintro ⟨g,a,rfl⟩
    obtain ⟨k,rfl,t⟩ := (kept _ _ _).mp a
    exact ⟨_,(kept _ _ _).mpr ⟨k,rfl,((labels s).1 no k).mp t⟩,(same_shift h true k).symm⟩
  rintro ⟨g,a,rfl⟩
  obtain ⟨k,rfl,t⟩ := (kept _ _ _).mp a
  exact ⟨_,(kept _ _ _).mpr ⟨k,rfl,((labels s).1 no k).mpr t⟩,same_shift h true k⟩

theorem resolves_pair {s : I → ℕ} (yes : Paired s)
    {D E : Table I} (h : Equilateral D) (ne : D ≠ E)
    (flip : relabel (shift false 1) D = E) :
    E ∉ orbit (colour true s) D ∧ E ∈ orbit (colour false s) D := by
  obtain ⟨fix,moves⟩ := (labels s).2 yes
  constructor
  · rintro ⟨g,a,e⟩
    obtain ⟨k,rfl,t⟩ := (kept _ _ _).mp a
    rw [fix k t] at e
    have id : shift true 0 = 1 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    rw [id] at e
    exact ne e
  rcases moves with t|t
  · exact ⟨_,(kept _ _ _).mpr ⟨1,rfl,t⟩,flip⟩
  have half := (relabel_iff _ D).mpr ((preserved_shift h false 2).mpr (.inr (.inl rfl)))
  have product : shift false 3 = shift false 2 * shift false 1 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  exact ⟨_,(kept _ _ _).mpr ⟨3,rfl,t⟩,by rw [product,← Recover.relabel_mul,half,flip]⟩

assert_kernel_only kept
assert_kernel_only labels
assert_kernel_only indistinguishable
assert_kernel_only resolves_pair

end
end TetraStereo.Combinatorics.RingBoundary.Flex.Four
