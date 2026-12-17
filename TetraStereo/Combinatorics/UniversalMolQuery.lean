import TetraStereo.Combinatorics.UniversalMolFrame
import TetraStereo.Combinatorics.UniversalMolPairs
import TetraStereo.Combinatorics.UniversalMeterStereo

/-! # Deciding the joint spatial interpretation of an admitted molecular graph -/
namespace TetraStereo.Combinatorics.UniversalStereo.MolQuery
open TetraStereo.OneCenter HexagonStrip

open Universal.Work

abbrev PointMap (m : RawMolecule) := Fin m.atomCount → V
abbrev Rows (m : RawMolecule) := List (Constraint (Fin m.atomCount))
abbrev Report (m : RawMolecule) := Coord (Fin m.atomCount) → ℚ

/-- This entry point handles tetrahedral marks and explicit extra rows.
An uninterpreted directional token must never be silently discarded. -/
def plain (m : RawMolecule) : Bool :=
  m.bonds.all fun b => b.kind.directional?.isNone

def Supported (m : RawMolecule) : Prop :=
  plain m = true ∧ MolFrame.Supported m

def Holds (m : RawMolecule) (law : MolPairs.Law) (extra : Rows m) (p : PointMap m) : Prop :=
  Function.Injective p ∧ MolPairs.Holds m law p ∧ MolFrame.Holds m p ∧
    ∀ c ∈ extra, c.Holds p

def build? (m : RawMolecule) (law : MolPairs.Law) (extra : Rows m) : Option (Rows m) :=
  if plain m then
    (MolFrame.compile? m).map fun cs => MolPairs.constraints m law ++ cs ++ extra
  else none

variable (m : RawMolecule) (law : MolPairs.Law) (extra : Rows m)

theorem build_iff (exact : m.WrittenNeighborExact) :
    (build? m law extra).isSome = true ↔ Supported m := by
  simp only [build?,Supported]
  cases h : plain m <;> simp [MolFrame.supported_iff m exact]

theorem realizes_iff {cs : Rows m} (h : build? m law extra = some cs) (p : PointMap m) :
    Realizes cs p ↔ Holds m law extra p := by
  unfold build? at h
  split at h
  · obtain ⟨fs,eq,rfl⟩ := Option.map_eq_some_iff.mp h
    have ef : (∀ c ∈ fs, c.Holds p) ↔ MolFrame.Holds m p := by
      rw [← MolFrame.compile_iff]
      constructor
      · exact fun yes => ⟨fs,eq,yes⟩
      · rintro ⟨cs,he,yes⟩
        obtain rfl := Option.some.inj (eq.symm.trans he)
        exact yes
    simp only [Realizes,Holds,List.forall_mem_append,MolPairs.constraints_iff,ef,and_assoc]
  contradiction

def solve? : Option Bool :=
  (build? m law extra).map (solve (List.finRange m.atomCount))

def check? (q : Report m) : Option Bool :=
  (build? m law extra).map (fun cs => check (List.finRange m.atomCount) cs q)

/-- Absence of a result is distinguished from a refuted model. -/
theorem solve_iff (exact : m.WrittenNeighborExact) (b : Bool) :
    solve? m law extra = some b ↔
      Supported m ∧ (b = true ↔ ∃ p, Holds m law extra p) := by
  rw [← build_iff m law extra exact,solve?]
  cases h : build? m law extra with
  | none => simp
  | some cs =>
    simp only [Option.map_some,Option.some.injEq,Option.isSome_some,true_and]
    simp_rw [← realizes_iff m law extra h]
    rw [← UniversalStereo.solve_iff _ _ (fun i : Fin m.atomCount => List.mem_finRange i)]
    cases b <;> cases solve (List.finRange m.atomCount) cs <;> simp

theorem check_iff (exact : m.WrittenNeighborExact) (q : Report m) (b : Bool) :
    check? m law extra q = some b ↔
      Supported m ∧ (b = true ↔ Holds m law extra (decode fun i => ↑(q i))) := by
  rw [← build_iff m law extra exact,check?]
  cases h : build? m law extra with
  | none => simp
  | some cs =>
    simp only [Option.map_some,Option.some.injEq,Option.isSome_some,true_and]
    rw [← realizes_iff m law extra h,← UniversalStereo.check_iff _ _ q (fun i : Fin m.atomCount => List.mem_finRange i)]
    cases b <;> cases check (List.finRange m.atomCount) cs q <;> simp

theorem check_sound (exact : m.WrittenNeighborExact) (q : Report m)
    (accepted : check? m law extra q = some true) : solve? m law extra = some true := by
  obtain ⟨domain,h⟩ := (check_iff m law extra exact q true).mp accepted
  exact (solve_iff m law extra exact true).mpr
    ⟨domain,iff_of_true rfl ⟨_,h.mp rfl⟩⟩

/-- Exact backend arithmetic accounting starts with the generated constraint list.
It excludes parsing, hydrogen expansion, graph scans and the policy callback. -/
theorem costs {cs : Rows m} (h : build? m law extra = some cs) (q : Report m) :
    let ids := List.finRange m.atomCount
    ((stereoSolveM ids cs).out = true ↔ ∃ p, Holds m law extra p) ∧
    (stereoSolveM ids cs).steps ≤ stereoSolveCost ids cs ∧
    ((stereoCheckM ids cs q).out = true ↔ Holds m law extra (decode fun i => ↑(q i))) ∧
    (stereoCheckM ids cs q).steps ≤ stereoCheckCost ids cs := by
  dsimp only
  have all : ∀ i : Fin m.atomCount, i ∈ List.finRange m.atomCount := fun i => List.mem_finRange i
  obtain ⟨a,b⟩ := stereoSolveM_spec _ cs all
  obtain ⟨c,d⟩ := stereoCheckM_spec _ cs q all
  simp_rw [realizes_iff m law extra h] at a c
  exact ⟨a,b,c,d⟩

assert_kernel_only build_iff
assert_kernel_only realizes_iff
assert_kernel_only solve_iff
assert_kernel_only check_iff
assert_kernel_only check_sound
assert_kernel_only costs

end TetraStereo.Combinatorics.UniversalStereo.MolQuery
