import TetraStereo.Engine.RingHydrogenPlacementExact
import TetraStereo.Engine.RingPublicationEquivalence

/-! Exact information in the public molecular report for a fixed ordered atom request.
The result concerns the written-placement and population rules of this evaluator.
The request supplies the atom IDs, including repetitions. Each returned entry needs
one letter with its case or a completed refusal. Failure of the entire request remains
distinct from a list of refusals. -/

set_option autoImplicit false
namespace TetraStereo.Engine.RingReportForgetting
open OneCenter CertifiedLocalizedCIPInput
open LocalizedChemicalRing (Input)
open RingGroupedReport (Report)
open RingNestedActivePair (Labels consistent)
open RingPublicationEquivalence (reflectLabel)
open RingWrittenPHReadings (WrittenPopulationReport fromRaw_iff_written_population)

abbrev Letter := Option LocalizedAuxiliaryLabel

def project (rows : Report) : List Letter :=
  rows.map fun row => row.2.map Prod.fst

def pair (v : Letter) : Option Labels :=
  v.map fun h => (h, reflectLabel h)

def restore (ids : List Nat) (letters : List Letter) : Report :=
  ids.zip (letters.map pair)

theorem pair_project {v : Option Labels} (ok : v.all consistent = true) :
    pair (v.map Prod.fst) = v := by
  rcases v with _ | ⟨(h | h), (k | k)⟩
  · rfl
  all_goals cases h <;> cases k <;> revert ok <;> decide

/-- The two-label format is redundant at *every* evaluated graph occurrence,
including auxiliary occurrences inside a ligand and pyramidal centres. -/
theorem state_recover {i : Input} (geom : LocalizedChemicalRing.coordinatesAdmitted i = true)
    (q : RingActivePairs.Site i) :
    ((RingChemicalGraphProof.state i q).map (Option.map Prod.fst)).map pair =
      RingChemicalGraphProof.state i q := by
  obtain ⟨v, hv, ok, _⟩ := RingChemicalGraphProof.total geom q
  rw [hv, Option.map_some, Option.map_some, pair_project ok]

theorem restore_correct {i : Input} (geom : LocalizedChemicalRing.coordinatesAdmitted i = true)
    {atoms : List i.certified.Atom} {rows : Report} (correct : RingChemicalReport.Correct i atoms rows) :
    restore (atoms.map Fin.val) (project rows) = rows := by
  unfold RingChemicalReport.Correct at correct
  induction correct with
  | nil => rfl
  | @cons a row atoms rows h _ ih =>
    let p : RingGraphPaths.Path i a [a] a := .origin
    have issued := (RingChemicalGraphProof.path_iff geom p row.2).mpr h.2
    have recovers := state_recover geom (RingGraphPaths.site p)
    rw [issued, Option.map_some, Option.map_some, Option.some.injEq] at recovers
    simp only [restore, project, List.map_cons, List.zip_cons_cons]
    exact congrArg₂ List.cons (Prod.ext h.1.symm recovers) ih

/-- Even a request whose answer requires agreement across many hydrogen
placements can be decoded from a single list of actual letters. -/
theorem restore_success {m : RawMolecule} {g : SpatialConfiguration} {ids : List Nat} {rows : Report}
    (found : RingHydrogenReport.fromRaw? m g ids = some rows) :
    restore ids (project rows) = rows := by
  obtain ⟨p, _, all⟩ := (RingHydrogenReport.fromRaw_graph_iff ..).mp found
  obtain ⟨ps, hps⟩ := RingPyramidalChoices.choices_exists p.sites p.positions
  obtain ⟨_, _, _, i, prep, atoms, names, correct⟩ := all ps hps
  obtain ⟨_, _, _, _, geom⟩ := prep.2
  rw [← names]
  exact restore_correct geom correct

def compact? (m : RawMolecule) (g : SpatialConfiguration) (ids : List Nat) : Option (List Letter) :=
  (RingHydrogenReport.fromRaw? m g ids).map project

theorem round_trip (m : RawMolecule) (g : SpatialConfiguration) (ids : List Nat) :
    (compact? m g ids).map (restore ids) = RingHydrogenReport.fromRaw? m g ids := by
  unfold compact?
  cases h : RingHydrogenReport.fromRaw? m g ids with
  | none => rfl
  | some rows => exact congrArg some (restore_success h)

/-- Full abstraction for the public report. Equality of compact outputs is
equivalent to agreement on every declaratively justified answer, quantifying
over the written P–H placements. No input-admission assumption is needed. -/
theorem compact_eq_iff (m n : RawMolecule) (g h : SpatialConfiguration) (ids : List Nat) :
    compact? m g ids = compact? n h ids ↔
      ∀ rows, WrittenPopulationReport m g ids rows ↔ WrittenPopulationReport n h ids rows := by
  simp only [← fromRaw_iff_written_population]
  constructor
  · intro eq rows
    rw [← round_trip m g ids, ← round_trip n h ids, eq]
  · intro eq
    exact congrArg (Option.map project) (Option.ext eq)

/-- Sharpness on the attainable outputs. Every other representation that
answers these same queries must distinguish any two distinct compact results. -/
theorem necessary {Code : Type} (encode : RawMolecule → SpatialConfiguration → Code)
    (ids : List Nat)
    (sufficient : ∀ m n g h, encode m g = encode n h →
      ∀ rows, WrittenPopulationReport m g ids rows ↔ WrittenPopulationReport n h ids rows)
    {m n : RawMolecule} {g h : SpatialConfiguration}
    (different : compact? m g ids ≠ compact? n h ids) : encode m g ≠ encode n h :=
  fun same => different ((compact_eq_iff ..).mpr (sufficient m n g h same))

end TetraStereo.Engine.RingReportForgetting

assert_kernel_only TetraStereo.Engine.RingReportForgetting.state_recover
assert_kernel_only TetraStereo.Engine.RingReportForgetting.round_trip
assert_kernel_only TetraStereo.Engine.RingReportForgetting.compact_eq_iff
assert_kernel_only TetraStereo.Engine.RingReportForgetting.necessary
