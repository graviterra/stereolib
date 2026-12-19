import TetraStereo.Combinatorics.UniversalMolValenceRuntime

/-!
# Source-level decisions

Reject a malformed source, the wrong expanded size, and an unsupported
model separately. Only a supported, correctly sized request can give a
negative model answer.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip
open MolQuery (Cert expanded PointMap Rows)

open MolQuery (Supply restrictTo)
open Universal

inductive Failure where
  | parse (e : ParserError)
  | size (expected actual : ℕ)
  | unsupported

variable {β : ℕ → Type} {n : ℕ}

def run (action : (m : RawMolecule) → Job m.atomCount → β m.atomCount)
    (src : String) (j : Job n) : Except Failure (β n) :=
  match parseAndNormalizeOpenSMILESCertified src with
  | .error e => .error (.parse e)
  | .ok c =>
    let m := expanded c
    if h : n = m.atomCount then
      let t : Job m.atomCount := h ▸ j
      if domain m t then .ok (h.symm ▸ action m t) else .error .unsupported
    else .error (.size n m.atomCount)

def decideSource (src : String) (j : Job n) := run (β := fun _ => Bool) solve src j
def sampleSource (src : String) (j : Job n) := run (β := fun k => Option (Record k)) sample src j
def atSource (x : Supply) (src : String) (j : Job n) :=
  run (β := fun _ => List (List RawBond)) (fun m t => replay m t (restrictTo m x)) src j

variable (action : (m : RawMolecule) → Job m.atomCount → β m.atomCount)
variable {src : String} {c : Cert}

theorem parse_error {e : ParserError} (h : parseAndNormalizeOpenSMILESCertified src = .error e)
    (j : Job n) : run action src j = .error (.parse e) := by simp [run,h]

variable (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
include parse

theorem size_error (j : Job n) (h : n ≠ (expanded c).atomCount) :
    run action src j = .error (.size n (expanded c).atomCount) := by simp [run,parse,h]

variable (j : Job (expanded c).atomCount)

theorem unsupported :
    run action src j = .error .unsupported ↔ ¬Supported (expanded c) j := by
  simp [run,parse,domain_iff _ j c.result.parsed.withExplicitHydrogens_writtenNeighborExact]

theorem run_iff (b : β (expanded c).atomCount) :
    run action src j = .ok b ↔ Supported (expanded c) j ∧ action (expanded c) j = b := by
  rw [← domain_iff _ j c.result.parsed.withExplicitHydrogens_writtenNeighborExact]
  cases h : domain (expanded c) j <;> simp [run,parse,h]

theorem decide_source :
    decideSource src j = .ok true ↔ Supported (expanded c) j ∧ ∃ p, Realized (expanded c) j p := by
  rw [decideSource,run_iff _ parse]
  exact and_congr_right fun d =>
    solve_iff _ _ d c.result.parsed.withExplicitHydrogens_writtenNeighborExact

theorem no_sample :
    sampleSource src j = .ok none ↔ Supported (expanded c) j ∧ ¬ ∃ p, Realized (expanded c) j p := by
  rw [sampleSource,run_iff _ parse]
  exact and_congr_right fun d =>
    sample_none _ _ d c.result.parsed.withExplicitHydrogens_writtenNeighborExact

theorem sample_valid (r : Record (expanded c).atomCount)
    (pass : sampleSource src j = .ok (some r)) :
    Supported (expanded c) j ∧ validate (expanded c) j r = true := by
  rw [sampleSource,run_iff _ parse] at pass
  exact ⟨pass.1,sample_verified _ _ pass.2⟩

theorem at_source (x : Supply) (out : List (List RawBond)) (pass : atSource x src j = .ok out)
    (ds : List RawBond) :
    ds ∈ out ↔ ∃ ls z, State (expanded c) j ds ls
        (decode fun i => ↑(restrictTo (expanded c) x i)) z := by
  rw [atSource,run_iff _ parse] at pass
  rw [← pass.2]
  exact replay_iff _ _ pass.1 c.result.parsed.withExplicitHydrogens_writtenNeighborExact _ _

assert_kernel_only parse_error
assert_kernel_only size_error
assert_kernel_only unsupported
assert_kernel_only run_iff
assert_kernel_only decide_source
assert_kernel_only no_sample
assert_kernel_only sample_valid
assert_kernel_only at_source
end TetraStereo.Combinatorics.UniversalStereo.Valence
