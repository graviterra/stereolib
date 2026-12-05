import Rule1bFocusRegions

namespace Rule1bLigandConflict
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open TetraStereo.Examples.BlueBookRingDuplicate (molecule)
open RingClosureFocusInference (Address)
open RingClosureOriginBisector (cut cut_exact)
open Rule1bFocusRegions (branches reverseOrder molecular_descriptor)
open private vertices descriptorAt? from Rule1bFocusRegions
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

inductive Observation where
  | alcoholR | cageBefore13 | cageBefore18 | cageBefore23
  deriving DecidableEq, Repr

open Observation

private def allObs := [alcoholR,cageBefore13,cageBefore18,cageBefore23]

/-- Use actual distances to the represented occurrences. Each cyclopropyl CH
is the real origin of both closure copies on its branch. -/
def accepts (v : CanonicalSourceTree) (p : Address) : Observation → Prop
  | .alcoholR => descriptorAt? v p = some .R
  | .cageBefore13 => nearer p [1,10,11,12,13]
  | .cageBefore18 => nearer p [1,10,16,17,18]
  | .cageBefore23 => nearer p [1,10,21,22,23]
where
  nearer p other := CanonicalComparisonFrame.pathDistance (1::p) [1,2] <
    CanonicalComparisonFrame.pathDistance (1::p) other

private def proxy (p : Address) : Observation → Bool
  | .alcoholR => reverseOrder p
  | .cageBefore13 => !decide ([10,11] <+: p)
  | .cageBefore18 => !decide ([10,16] <+: p)
  | .cageBefore23 => !decide ([10,21] <+: p)

private theorem reduces {v : CanonicalSourceTree} (checked : Rule1bFocusRegions.verifies molecule v = true)
    {p : Address} (real : p ∈ vertices molecule v) (c : Observation) :
    accepts v p c ↔ proxy p c = true := by
  cases c with
  | alcoholR =>
    simp only [accepts,proxy,molecular_descriptor checked real]
    cases reverseOrder p <;> decide
  | cageBefore13 | cageBefore18 | cageBefore23 =>
    simp only [accepts,accepts.nearer]
    rw [← cut_exact]
    change (RingClosureOriginBisector.Cut.wins ⟨some (1 :: _),false⟩ (1 :: p) = true) ↔ _
    simp [RingClosureOriginBisector.Cut.wins,proxy]

private def witness : Observation → Address
  | .alcoholR => []
  | .cageBefore13 => [10,11]
  | .cageBefore18 => [10,16]
  | .cageBefore23 => [10,21]

/-- A whole-ligand descriptor and three duplicate priorities form an
inconsistent set, while deleting any one leaves a realized molecular focus. -/
theorem minimal_four {v : CanonicalSourceTree} (checked : Rule1bFocusRegions.verifies molecule v = true) :
    (¬ ∃ p ∈ vertices molecule v, ∀ c ∈ allObs, accepts v p c) ∧
    ∀ drop ∈ allObs, ∃ p ∈ vertices molecule v, ∀ c ∈ allObs, c ≠ drop → accepts v p c := by
  constructor
  · rintro ⟨p,real,all⟩
    have each (c) (hc : c ∈ allObs) := (reduces checked real c).mp (all c hc)
    have r := each alcoholR (by decide)
    have a := each cageBefore13 (by decide)
    have b := each cageBefore18 (by decide)
    have c := each cageBefore23 (by decide)
    simp [proxy] at a b c
    simp [proxy,reverseOrder,branches,a,b,c] at r
  · intro drop _
    have facts := checked
    simp only [Rule1bFocusRegions.verifies,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at facts
    have hd : witness drop ∈ ([] :: branches) := by cases drop <;> decide
    have real := facts.2.2 _ hd
    refine ⟨_,real,?_⟩
    intro c _ different
    apply (reduces checked real c).mpr
    cases drop <;> cases c <;> first | contradiction | decide

end Rule1bLigandConflict
assert_kernel_only Rule1bLigandConflict.minimal_four
