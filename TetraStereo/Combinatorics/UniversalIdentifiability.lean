import TetraStereo.Combinatorics.UniversalQuantified
import TetraStereo.Combinatorics.UniversalShoulders

/-!
# When is one binary conclusion valid across every allowed model?

Report two independent existence bits. The first witnesses an admissible
parameter choice with a realization. The second witnesses one with no
realization whatsoever. Both false is an empty model class. Both true
is a certificate against every answer that ignores the parameters.
-/
namespace TetraStereo.Combinatorics.Universal.Identification
open Quantified HexagonCage.Runtime
section Main
variable {μ ξ : Type}
  (params : List μ) (coords : List ξ) (domain : Formula μ) (body : Formula (μ ⊕ ξ))

def query (yes : Bool) : Quantified (μ ⊕ ξ) :=
  let solution := exList (coords.map Sum.inr) (.atom body)
  exList (params.map Sum.inl) (.and (measured domain) (if yes then solution else solution.not))

def Fits (u : μ → ℝ) := ∃ x : ξ → ℝ, body.Holds (Sum.elim u x)

variable [DecidableEq μ] [DecidableEq ξ]

def report : Bool × Bool :=
  ((query params coords domain body true).run,(query params coords domain body false).run)

def reportM :=
  (query params coords domain body true).runM.both
    (query params coords domain body false).runM Prod.mk

theorem reportM_spec :
    (reportM params coords domain body).out = report params coords domain body ∧
    (reportM params coords domain body).steps =
      (query params coords domain body true).runCost +
      (query params coords domain body false).runCost + 1 := by
  simp only [reportM,Meter.both,report,runM_out,(runM_spec _).2,and_self]

variable (hp : ∀ i, i ∈ params) (hc : ∀ i, i ∈ coords)
include hp hc

theorem report_iff :
    ((report params coords domain body).1 = true ↔ ∃ u, domain.Holds u ∧ Fits body u) ∧
    ((report params coords domain body).2 = true ↔ ∃ u, domain.Holds u ∧ ¬ Fits body u) := by
  simp only [report,query,run_iff,exists_left params hp,Holds,measured_iff,if_true,
    Bool.false_eq_true,if_false,exists_right coords hc,Fits]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem empty_iff :
    report params coords domain body = (false,false) ↔ ¬ domain.Sat := by
  obtain ⟨hy,hn⟩ := report_iff params coords domain body hp hc
  rw [Prod.ext_iff]
  simp only [← Bool.not_eq_true,hy,hn,Formula.Sat]
  constructor
  · rintro ⟨a,b⟩ ⟨u,hu⟩
    exact b ⟨u,hu,fun h => a ⟨u,hu,h⟩⟩
  exact fun h => ⟨fun ⟨u,hu,_⟩ => h ⟨u,hu⟩,fun ⟨u,hu,_⟩ => h ⟨u,hu⟩⟩

theorem disagreement_iff :
    report params coords domain body = (true,true) ↔
    ∀ answer : Bool, ∃ u, domain.Holds u ∧ ¬ (answer = true ↔ Fits body u) := by
  obtain ⟨hy,hn⟩ := report_iff params coords domain body hp hc
  rw [Prod.ext_iff]
  simp only [hy,hn]
  constructor
  · rintro ⟨a,b⟩ answer
    cases answer
    · simpa using a
    · simpa using b
  intro h
  exact ⟨by simpa using h false,by simpa using h true⟩

theorem identifiable_iff :
    (report params coords domain body).1 ≠ (report params coords domain body).2 ↔
    domain.Sat ∧ ∃ answer : Bool, ∀ u, domain.Holds u → (answer = true ↔ Fits body u) := by
  have h := disagreement_iff params coords domain body hp hc
  have e := empty_iff params coords domain body hp hc
  have g : (∃ answer : Bool, ∀ u, domain.Holds u → (answer = true ↔ Fits body u)) ↔
      report params coords domain body ≠ (true,true) := by
    rw [Ne,h]
    push Not
    rfl
  rw [g,← not_iff_not.mp (show ¬(report params coords domain body ≠ (false,false)) ↔
    ¬domain.Sat by simpa [ne_eq] using e)]
  generalize report params coords domain body = z
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> decide


assert_kernel_only reportM_spec
assert_kernel_only empty_iff
assert_kernel_only disagreement_iff
assert_kernel_only identifiable_iff

end Main

namespace Example

/-- Uncertainty about the tolerance itself, in Å. The depth variable
was already projected out by the exact shoulder theorem. -/
def allowances (a b : ℚ) : Formula Unit :=
  .and (.le (.rat a) (.var ())) (.le (.var ()) (.rat b))

def projected : Formula (Unit ⊕ Empty) := .le (.rat (1/300)) (.var (.inl ()))

theorem fits_iff (u : Unit → ℝ) (hu : 0 ≤ u ()) :
    Fits projected u ↔ Overlap.allE (129/100) (1/100) (u ()) (u ()) (u ()) := by
  rw [Overlap.threshold _ hu]
  norm_num [Fits,projected]

theorem disagreement : report [()] [] (allowances 0 (1/200)) projected = (true,true) := by
  obtain ⟨hy,hn⟩ := report_iff [()] [] (allowances 0 (1/200)) projected (by simp) (by simp)
  apply Prod.ext
  · apply hy.mpr
    exact ⟨fun _ => 1/300,by norm_num [allowances],by norm_num [Fits,projected]⟩
  · apply hn.mpr
    exact ⟨fun _ => 0,by norm_num [allowances],by norm_num [Fits,projected]⟩

#guard report [()] [] (allowances 0 (1/200)) projected == (true,true)
#guard report [()] [] (allowances 0 (1/400)) projected == (false,true)
#guard report [()] [] (allowances (1/300) (1/200)) projected == (true,false)
#guard report [()] [] (allowances (1/200) 0) projected == (false,false)

assert_kernel_only fits_iff
assert_kernel_only disagreement
end Example
end TetraStereo.Combinatorics.Universal.Identification
