import TetraStereo.Combinatorics.UniversalSpinPositiveDecision
import TetraStereo.Combinatorics.UniversalMolValenceSource

/-!
# Ground-state character constraints on a molecular realization

A job can test expressions in the same promoted bonds, lone-pair counts
and shape features that its existing observations use. The added test
runs outside any bound variables in the original observation law.

The spin sites and the expressions for exchange weights are supplied
by the model. The source decision checks their symmetry, ground energy
and character jointly with the original state. Replay checks every
electronic allocation against one fixed placement.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip Universal
open MolQuery (Cert expanded PointMap Supply restrictTo)
open SpinReturn (Bottom)
open SpinReturn.Positive (characterF character_iff weights)
open SpinReturn.Lattice.Network (H)
open Equiv (Perm)

/-- Conjoin a new reading while retaining the old law and all algebraic pins. -/
def Job.withTest {n : ℕ} (j : Job n) (f : Formula (Gauge n)) : Job n :=
  { j with observations := { j.observations with law := .and j.observations.law (.atom f) } }

section
variable (m : RawMolecule) (j : Job m.atomCount) (f : Formula (Gauge m.atomCount))

theorem withTest_supported : Supported m (j.withTest f) ↔ Supported m j := Iff.rfl

theorem withTest_state (ds : List RawBond) (ls : Fin m.atomCount → ℕ) (p w : PointMap m) :
    State m (j.withTest f) ds ls p w ↔ State m j ds ls p w ∧ f.Holds (reading ds ls p) := by
  constructor
  · rintro ⟨a,b,⟨c,d⟩,e⟩
    exact ⟨⟨a,b,c,e⟩,d⟩
  · rintro ⟨⟨a,b,c,e⟩,d⟩
    exact ⟨a,b,⟨c,d⟩,e⟩

theorem withTest_fibre (ok : Supported m j) (h : m.WrittenNeighborExact)
    {r : Record m.atomCount} (tags : r.map Prod.fst = names m.atomCount)
    {x} (hx : Choice.States r x) (ds : List RawBond) :
    ds ∈ fibre m (j.withTest f) r ↔
      ∃ ls w, State m j ds ls (decode x) w ∧ f.Holds (reading ds ls (decode x)) := by
  rw [fibre_iff m (j.withTest f) ok h tags hx ds]
  simp only [withTest_state]
end

section
variable {src : String} {c : Cert}
  (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
  (j : Job (expanded c).atomCount) (f : Formula (Gauge (expanded c).atomCount))
include parse

theorem withTest_decide_source :
    decideSource src (j.withTest f) = .ok true ↔
      Supported (expanded c) j ∧
      ∃ p ds ls w, State (expanded c) j ds ls p w ∧ f.Holds (reading ds ls p) := by
  rw [decide_source parse, withTest_supported]
  simp only [Realized, withTest_state]

theorem withTest_at_source (x : Supply) (out : List (List RawBond))
    (pass : atSource x src (j.withTest f) = .ok out) (ds : List RawBond) :
    ds ∈ out ↔ ∃ ls w, State (expanded c) j ds ls
      (decode fun i => ↑(restrictTo (expanded c) x i)) w ∧
      f.Holds (reading ds ls (decode fun i => ↑(restrictTo (expanded c) x i))) := by
  rw [at_source parse (j.withTest f) x out pass ds]
  simp only [withTest_state]
end

variable {I : Type} [Fintype I] [LinearOrder I]

section
variable {n : ℕ} (J : I → I → Expr (Gauge n)) (E : Expr (Gauge n))
  (g : Perm I) (z : Expr (Gauge n))

def Job.withSpin (j : Job n) : Job n := j.withTest (characterF J E g z)

/-- The ordered exchange table is invariant, the energy is least, and
the proposed value equals the trace on the whole ground space. -/
def SpinReading (ρ : Gauge n → ℝ) : Prop :=
  (∀ i j, weights J ρ (g i) (g j) = weights J ρ i j) ∧
  Bottom (H (weights J ρ)) (E.eval ρ : ℂ) ∧
  (z.eval ρ : ℂ) = SpinReturn.reading (H (weights J ρ)) (E.eval ρ : ℂ)
    (SpinReturn.Binary.action I g)

theorem spin_iff (ρ : Gauge n → ℝ) :
    (characterF J E g z).Holds ρ ↔ SpinReading J E g z ρ :=
  character_iff J E g z ρ
end

section
variable {src : String} {c : Cert}
  (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
  (j : Job (expanded c).atomCount)
  (J : I → I → Expr (Gauge (expanded c).atomCount)) (E : Expr (Gauge (expanded c).atomCount))
  (g : Perm I) (z : Expr (Gauge (expanded c).atomCount))
include parse

theorem spin_decide_source :
    decideSource src (j.withSpin J E g z) = .ok true ↔
      Supported (expanded c) j ∧
      ∃ p ds ls w, State (expanded c) j ds ls p w ∧ SpinReading J E g z (reading ds ls p) := by
  rw [Job.withSpin, withTest_decide_source parse]
  simp only [spin_iff]

theorem spin_at_source (x : Supply) (out : List (List RawBond))
    (pass : atSource x src (j.withSpin J E g z) = .ok out) (ds : List RawBond) :
    ds ∈ out ↔ ∃ ls w, State (expanded c) j ds ls
      (decode fun i => ↑(restrictTo (expanded c) x i)) w ∧
      SpinReading J E g z (reading ds ls (decode fun i => ↑(restrictTo (expanded c) x i))) := by
  rw [withTest_at_source parse j (characterF J E g z) x out pass ds]
  simp only [spin_iff]
end

assert_kernel_only withTest_supported
assert_kernel_only withTest_state
assert_kernel_only withTest_fibre
assert_kernel_only withTest_decide_source
assert_kernel_only withTest_at_source
assert_kernel_only spin_iff
assert_kernel_only spin_decide_source
assert_kernel_only spin_at_source

end TetraStereo.Combinatorics.UniversalStereo.Valence
