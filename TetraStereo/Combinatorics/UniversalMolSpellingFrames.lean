import TetraStereo.Combinatorics.UniversalMolSpellingGraph
import TetraStereo.Combinatorics.UniversalMolFrame

/-! # Exact transport of the fusion marks under both decalin spellings -/
namespace TetraStereo.Combinatorics.UniversalStereo.MolSpelling
open TetraStereo.OneCenter HexagonStrip MolDecalin

local instance : NeZero graph.atomCount := ⟨by decide⟩

def second (cis : Bool) : Sense := if cis then .negative else .positive

/-- Express both SDF frames in the parser's atom coordinates. -/
def hands (cis : Bool) : List (Constraint (Fin (expanded cis).atomCount)) :=
  let f := (toSDF cis).symm
  [.hand (f 1) (f 10) (f 2) (f 6) .negative,
   .hand (f 8) (f 0) (f 11) (f 3) (second cis)]

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- This check includes all 28 rows. Only the two fusion marks occur. -/
theorem marks (cis : Bool) :
    MolFrame.compile? (expanded cis) = some (hands cis) := by
  cases cis <;> decide +kernel

theorem supported (cis : Bool) : MolFrame.Supported (expanded cis) := by
  apply (MolFrame.supported_iff _ (admitted cis).2).mp
  rw [marks]
  rfl

theorem pull_hands (cis : Bool) (p : Atom → V) :
    MolFrame.Holds (expanded cis) (p ∘ toSDF cis) ↔
      (Constraint.hand (1 : Atom) 10 2 6 .negative).Holds p ∧
      (Constraint.hand (8 : Atom) 0 11 3 (second cis)).Holds p := by
  rw [← MolFrame.compile_iff,marks]
  simp [hands,Constraint.Holds]

/-- Reusing exactly the same coordinates across both spellings cannot
satisfy both. The only change of sign occurs at the second junction. -/
theorem exclusive (cis : Bool) (p : Atom → V)
    (h : MolFrame.Holds (expanded cis) (p ∘ toSDF cis)) :
    ¬ MolFrame.Holds (expanded (!cis)) (p ∘ toSDF (!cis)) := by
  intro bad
  have a := ((pull_hands _ _).mp h).2
  have b := ((pull_hands _ _).mp bad).2
  cases cis <;> simp [second, Constraint.Holds, Sense.accepts] at a b
  · exact (lt_asymm a b)
  · exact (lt_asymm a b)

assert_kernel_only marks
assert_kernel_only supported
assert_kernel_only pull_hands
assert_kernel_only exclusive
end TetraStereo.Combinatorics.UniversalStereo.MolSpelling
