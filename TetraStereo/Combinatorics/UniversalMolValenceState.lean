import TetraStereo.Combinatorics.UniversalMolValenceEvidence
import TetraStereo.Combinatorics.UniversalMolValenceFrameLift
import TetraStereo.Combinatorics.UniversalMolValenceAxisAll

/-!
# An electronic and spatial state over one shared expanded molecular graph

The input rows and reported measurements are indexed by actual atoms.
A localizing selection supplies additional bond orders only where a
constraint explicitly refers to such a choice. In particular the
baseline length policy still reads the normalized source bond table.

A state has an electronic assignment, one set of real positions and an
outward witness for configured pyramids. Only the real sites occur in
contacts and bond lengths. Hidden sites are projected away in the
executable representation, not counted as new molecular shapes.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip
open MolQuery (Cert expanded PointMap Rows)
open Universal Intrinsic.Lens.Intake.Admit

/-- Order 0 is a nonbond, orders 1–3 are normalized bond orders. Aromatic
input contributes order one at this stage. A pair override is read only
at (i,j) with i < j, using zero-based expanded indices. -/
structure Job (n : ℕ) where
  shells : Lewis.Profile := #[]
  byOrder : Array Band := #[]
  byPair : Array (Array (Option Band)) := #[]
  extra : List (Constraint (Fin n)) := []
  embedded : Bool := true
  /-- Require two supported wings even without slash notation. This
  mode declines e.g. terminal carbonyl groups and cumulene interiors. -/
  allDouble : Bool := false
  tilt : ℚ := 1
  observations : Evidence n := {}

variable {n : ℕ}

def Job.validTables (j : Job n) : Bool :=
  decide (j.byOrder.size ≤ 4 ∧ j.byPair.size ≤ n) &&
    (List.finRange j.byPair.size).all fun i =>
      let row := j.byPair[i]
      decide (row.size ≤ n) &&
        (List.finRange row.size).all fun k => row[k].isNone || decide (i.val < k.val)

def Job.law (j : Job n) : MolPairs.Law :=
  Plan.law {byOrder := j.byOrder, byPair := j.byPair}

abbrev Test (n : ℕ) := Formula (Coord (Fin n))

variable (m : RawMolecule) (j : Job m.atomCount)

def Supported :=
  (j.validTables = true ∧ ∀ i, (Lewis.electrons (Lewis.atom m i).element).isSome = true) ∧
  j.shells.size ≤ m.atomCount ∧ 0 < j.tilt ∧ j.tilt ≤ 1 ∧
  Frame.Supported m ∧ (if j.allDouble then Axis.All.Supported m else Axis.Supported m)

def axes : Option (Test m.atomCount) :=
  if j.allDouble then Axis.All.compile? m j.tilt else Axis.Tilt.compile? m j.tilt

def oriented (p : PointMap m) :=
  if j.allDouble then Axis.All.Holds m j.tilt p else Axis.Tilt.Holds m j.tilt p

theorem axes_supported :
    (axes m j).isSome = true ↔ (if j.allDouble then Axis.All.Supported m else Axis.Supported m) := by
  cases h : j.allDouble <;> simp [axes,h,Axis.All.supported_iff,Axis.Tilt.supported_iff]

theorem axes_iff (ρ : Coord (Fin m.atomCount) → ℝ) :
    (∃ f, axes m j = some f ∧ f.Holds ρ) ↔ oriented m j (decode ρ) := by
  cases h : j.allDouble
  · simpa only [axes,oriented,h,Bool.false_eq_true,if_false] using Axis.Tilt.compile_iff m j.tilt ρ
  simpa only [axes,oriented,h,if_true] using Axis.All.compile_iff m j.tilt ρ

def domain : Bool :=
  j.validTables && (List.finRange m.atomCount).all (fun i => (Lewis.electrons (Lewis.atom m i).element).isSome) &&
    decide (j.shells.size ≤ m.atomCount ∧ 0 < j.tilt ∧ j.tilt ≤ 1) &&
    (Frame.compile? m).isSome && (axes m j).isSome

theorem domain_iff (h : m.WrittenNeighborExact) :
    domain m j = true ↔ Supported m j := by
  simp [Supported,domain,Frame.supported_iff m h,axes_supported,and_assoc]


def Skeleton (p z : PointMap m) : Prop :=
  Function.Injective p ∧ MolPairs.Holds m j.law p ∧ Frame.Lifted m p z ∧
  oriented m j p ∧
  (j.embedded = true → MolDecalin.Embedded m p) ∧ ∀ c ∈ j.extra, c.Holds p

def State (ds : List RawBond) (ls : Fin m.atomCount → ℕ) (p z : PointMap m) :=
  Lewis.Allocation j.shells m ds ls ∧ Skeleton m j p z ∧ j.observations.Matches ds ls p

def Realized (p : PointMap m) := ∃ ds ls z, State m j ds ls p z

def base : Test m.atomCount :=
  if domain m j then
    let fs := (Frame.compile? m).getD []
    let sides := (axes m j).getD .bot
    (UniversalStereo.compile (List.finRange m.atomCount)
      (MolPairs.constraints m j.law ++ (fs ++ (MolDirection.guardRows m j.embedded ++ j.extra)))).and sides
  else .bot

variable (ok : Supported m j) (exact : m.WrittenNeighborExact)
include ok exact

theorem base_iff (ρ : Coord (Fin m.atomCount) → ℝ) :
    (base m j).Holds ρ ↔ ∃ z, Skeleton m j (decode ρ) z := by
  obtain ⟨fs,hf⟩ := Option.isSome_iff_exists.mp ((Frame.supported_iff m exact).mpr ok.2.2.2.2.1)
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((axes_supported m j).mpr ok.2.2.2.2.2)
  have ax := axes_iff m j ρ
  have frm := Frame.compile_iff m (decode ρ)
  simp only [hf,Option.some.injEq,exists_eq_left'] at frm
  simp only [ha,Option.some.injEq,exists_eq_left'] at ax
  have guard (inj : Function.Injective (decode ρ)) :
      (∀ c ∈ MolDirection.guardRows m j.embedded, c.Holds (decode ρ)) ↔
      (j.embedded = true → MolDecalin.Embedded m (decode ρ)) := by
    cases he : j.embedded <;> simp [MolDirection.guardRows,MolGuard.sparseRows_iff m _ inj]
  simp only [base,(domain_iff m j exact).mpr ok,if_true,hf,ha,Option.getD_some,Formula.Holds,
    UniversalStereo.compile_iff _ _ _ List.mem_finRange,Realizes,List.forall_mem_append,
    MolPairs.constraints_iff,frm,ax]
  constructor
  · rintro ⟨⟨inj,pr,fr,g,ex⟩,side⟩
    exact ⟨_,inj,pr,Frame.canonical_lifts m _ fr,side,(guard inj).mp g,ex⟩
  rintro ⟨z,inj,pr,fr,side,g,ex⟩
  exact ⟨⟨inj,pr,Frame.lifted_projects m _ fr,(guard inj).mpr g,ex⟩,side⟩

def branch (ds : List RawBond) :=
  (base m j).and (j.observations.test ds (Lewis.lone j.shells m))

/-- Keep the spatial test outside the disjunction. An empty electronic
search terminates before compiling the spatial rows. -/
def program : Test m.atomCount :=
  let xs := Lewis.choices j.shells m
  if xs.isEmpty then .bot else
    (base m j).and (Formula.any xs fun ds => j.observations.test ds (Lewis.lone j.shells m))

omit ok exact in
theorem program_branches (ρ : Coord (Fin m.atomCount) → ℝ) :
    (program m j).Holds ρ ↔ ∃ ds ∈ Lewis.choices j.shells m, (branch m j ds).Holds ρ := by
  unfold program
  dsimp only
  split
  · next h =>
    rw [List.isEmpty_iff.mp h]
    simp [Formula.Holds]
  simp only [Formula.Holds,Formula.holds_any,branch]
  constructor
  · rintro ⟨b,ds,mem,h⟩
    exact ⟨ds,mem,b,h⟩
  rintro ⟨ds,mem,b,h⟩
  exact ⟨b,ds,mem,h⟩

theorem branch_iff (ds : List RawBond) (ρ : Coord (Fin m.atomCount) → ℝ) :
    ds ∈ Lewis.choices j.shells m ∧ (branch m j ds).Holds ρ ↔
      ∃ ls z, State m j ds ls (decode ρ) z := by
  rw [branch,Formula.Holds,base_iff m j ok exact,Evidence.test_iff,← Lewis.recover]
  constructor
  · rintro ⟨h,⟨z,hz⟩,obs⟩
    exact ⟨_,z,h,hz,obs⟩
  rintro ⟨ls,z,h,hz,obs⟩
  obtain rfl := (Lewis.allocation_iff _ _ _ _ |>.mp h).2.2
  exact ⟨h,⟨_,hz⟩,obs⟩

theorem program_iff (ρ : Coord (Fin m.atomCount) → ℝ) :
    (program m j).Holds ρ ↔ Realized m j (decode ρ) := by
  simp only [program_branches,Realized,branch_iff m j ok exact]

theorem pose_iff (p : PointMap m) :
    (program m j).Holds (encode p) ↔ Realized m j p := by
  rw [program_iff m j ok exact,decode_encode]

theorem sat_iff : (program m j).Sat ↔ ∃ p, Realized m j p := by
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨_,(program_iff m j ok exact ρ).mp h⟩
  rintro ⟨p,h⟩
  exact ⟨_,(pose_iff m j ok exact p).mpr h⟩

assert_kernel_only axes_supported
assert_kernel_only axes_iff
assert_kernel_only domain_iff
assert_kernel_only base_iff
assert_kernel_only branch_iff
assert_kernel_only program_branches
assert_kernel_only program_iff
assert_kernel_only pose_iff
assert_kernel_only sat_iff

end TetraStereo.Combinatorics.UniversalStereo.Valence
