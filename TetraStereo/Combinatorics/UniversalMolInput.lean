import TetraStereo.Combinatorics.UniversalMolQuery
import TetraStereo.Combinatorics.UniversalMolFrameSource

/-! # From certified OpenSMILES intake to exact geometry, including the original marked rows -/
namespace TetraStereo.Combinatorics.UniversalStereo.MolQuery
open TetraStereo.OneCenter HexagonStrip


abbrev Cert := CertifiedChemistryNormalizationResult
def expanded (c : Cert) := c.result.parsed.withExplicitHydrogens

/-- A policy may inspect the whole expanded molecule. Its extra constraints
have no dangling references, since all atom ids live in the same finite type. -/
structure Policy where
  law : RawMolecule → MolPairs.Law
  extra : (m : RawMolecule) → Rows m := fun _ => []

/-- A coordinate name uses the input numbering with appended hydrogen ids. -/
abbrev Supply := ℕ → Fin 3 → ℚ

def restrictTo (m : RawMolecule) (r : Supply) : Report m := fun i => r i.1.val i.2

/-- Distinguish parsing failure, unsupported stereochemistry, and an
answer on a supported graph. A failed witness does not refute existence. -/
def run (src : String) (spec : Policy) (report : Option Supply) :
    Except ParserError (Option Bool) :=
  match parseAndNormalizeOpenSMILESCertified src with
  | .error e => .error e
  | .ok c =>
    let m := expanded c
    .ok (match report with
      | none => solve? m (spec.law m) (spec.extra m)
      | some r => check? m (spec.law m) (spec.extra m) (restrictTo m r))

def SourcePose (c : Cert) (spec : Policy) (p : PointMap (expanded c)) : Prop :=
  Function.Injective p ∧
  MolPairs.Holds (expanded c) (spec.law (expanded c)) p ∧
  MolFrame.SourceHolds c.result.parsed p ∧
  ∀ a ∈ spec.extra (expanded c), a.Holds p

theorem source_iff (c : Cert) (spec : Policy) (p : PointMap (expanded c)) :
    SourcePose c spec p ↔ Holds (expanded c) (spec.law (expanded c)) (spec.extra (expanded c)) p := by
  unfold SourcePose Holds
  rw [← MolFrame.certified_iff c p, MolFrame.compile_iff]
  rfl

variable {src : String} {c : Cert} (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
include parse

theorem run_solve (spec : Policy) (b : Bool) :
    run src spec none = .ok (some b) ↔
      Supported (expanded c) ∧ (b = true ↔ ∃ p, SourcePose c spec p) := by
  unfold run
  rw [parse]
  simp only [Except.ok.injEq]
  simp_rw [source_iff]
  exact solve_iff _ _ _ c.result.parsed.withExplicitHydrogens_writtenNeighborExact b

theorem run_check (spec : Policy) (r : Supply) (b : Bool) :
    run src spec (some r) = .ok (some b) ↔ Supported (expanded c) ∧
      (b = true ↔ SourcePose c spec (decode fun i => ↑(restrictTo (expanded c) r i))) := by
  unfold run
  rw [parse,source_iff]
  simp only [Except.ok.injEq]
  exact check_iff _ _ _ c.result.parsed.withExplicitHydrogens_writtenNeighborExact _ b

theorem unsupported (spec : Policy) (r : Option Supply) :
    run src spec r = .ok none ↔ ¬ Supported (expanded c) := by
  rw [← build_iff (expanded c) (spec.law (expanded c)) (spec.extra (expanded c))
    c.result.parsed.withExplicitHydrogens_writtenNeighborExact]
  unfold run
  rw [parse]
  cases r <;> simp [solve?,check?]

theorem accepts (spec : Policy) (r : Supply) (h : run src spec (some r) = .ok (some true)) :
    run src spec none = .ok (some true) := by
  obtain ⟨dom,pass⟩ := (run_check parse spec r true).mp h
  exact (run_solve parse spec true).mpr ⟨dom,iff_of_true rfl ⟨_,pass.mp rfl⟩⟩

assert_kernel_only source_iff
assert_kernel_only run_solve
assert_kernel_only run_check
assert_kernel_only unsupported
assert_kernel_only accepts

end TetraStereo.Combinatorics.UniversalStereo.MolQuery
