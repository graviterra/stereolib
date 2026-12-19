import TetraStereo.Combinatorics.UniversalSpinPositiveReturn
import TetraStereo.Combinatorics.UniversalSpinValence

/-!
# A concealed return in a common molecular realization

The three controls are three exchange laws on the same state.
All tests share one placement and one electronic allocation. Neither
the active sites nor their interaction laws are inferred by the parser.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip Universal
open MolQuery (Cert expanded PointMap Supply restrictTo)
open SpinReturn (Concealed)
open SpinReturn.Positive (weights concealedF concealedF_iff)
open SpinReturn.Lattice.Network (SymmetricWeights system)
open Equiv (Perm)

variable {I G : Type} [Fintype I] [LinearOrder I] [Group G]

section
variable {n : ℕ} (J K L : I → I → Expr (Gauge n)) (s : Expr (Gauge n))
    (site : G →* Perm I) (gs : List G)

def Job.withReturn (j : Job n) : Job n := j.withTest (concealedF J K L s site gs)

def SpinReturnAt (ρ : Gauge n → ℝ) : Prop :=
  ∃ (hj : SymmetricWeights site (weights J ρ)) (hk : SymmetricWeights site (weights K ρ))
    (hl : SymmetricWeights site (weights L ρ)),
    Concealed (system site _ hj) (system site _ hk) (system site _ hl) (s.eval ρ : ℂ)

theorem return_iff [Fintype G] (cover : ∀ h, h ∈ gs) (ρ : Gauge n → ℝ) :
    (concealedF J K L s site gs).Holds ρ ↔ SpinReturnAt J K L s site ρ :=
  concealedF_iff J K L s site gs cover ρ
end

variable [Fintype G] {src : String} {c : Cert}
    (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
    (j : Job (expanded c).atomCount)
    (J K L : I → I → Expr (Gauge (expanded c).atomCount))
    (s : Expr (Gauge (expanded c).atomCount))
    (site : G →* Perm I) (gs : List G) (cover : ∀ h, h ∈ gs)
include parse cover

theorem return_decide_source :
    decideSource src (j.withReturn J K L s site gs) = .ok true ↔
      Supported (expanded c) j ∧
        ∃ p ds ls w, State (expanded c) j ds ls p w ∧
          SpinReturnAt J K L s site (reading ds ls p) := by
  rw [Job.withReturn, withTest_decide_source parse]
  simp only [return_iff _ _ _ _ _ _ cover]

theorem return_at_source (x : Supply) (out : List (List RawBond))
    (pass : atSource x src (j.withReturn J K L s site gs) = .ok out) (ds : List RawBond) :
    ds ∈ out ↔ ∃ ls w, State (expanded c) j ds ls
      (decode fun i => ↑(restrictTo (expanded c) x i)) w ∧
      SpinReturnAt J K L s site (reading ds ls (decode fun i => ↑(restrictTo (expanded c) x i))) := by
  rw [Job.withReturn] at pass
  rw [withTest_at_source parse j _ x out pass ds]
  simp only [return_iff _ _ _ _ _ _ cover]

assert_kernel_only return_iff
assert_kernel_only return_decide_source
assert_kernel_only return_at_source

end TetraStereo.Combinatorics.UniversalStereo.Valence
