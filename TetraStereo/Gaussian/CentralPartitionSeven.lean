import TetraStereo.Gaussian.CentralPartitionLaw
import TetraStereo.Gaussian.CentralPartitionCyclic
import TetraStereo.Gaussian.CentralPartitionPolynomial
import TetraStereo.Gaussian.ScalarVectorOrbit
import TetraStereo.Gaussian.ScalarVisible

/-!
# Graviterra — central and cyclic tests on the original seven readings

The single-trajectory criterion is unconditional. If every invariant
unary label is a central summand, central polynomial kernels alone
suffice. If the agreement masses of the center also sum to one, the
visible field then determines the entire ordinary scalar degree law.
An alternative binary direction test needs no unary summands.
The first test is independent of these additional inputs.
-/

noncomputable section
namespace Graviterra.Gaussian.Seven
open Function Set Hat Shear ScalarTerms ScalarTable ScalarIteration CentralPartition
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

theorem cyclic_solution (c : Dyadic.Field2) :
    letI := scalars Γ u hu
    (∃ j, Solution u hu c j) ↔ ∀ n, Cyclic (observed Γ u hu) (M u hu c) n := by
  letI := scalars Γ u hu
  have h := contains_observed Γ u hu
  have a := experiment Γ u hu
  rw [solution_iff,← avoids_iff_good]
  exact cyclic_iff a.old h.rankClosed h.linear (a.ordinary.has c) (a.keepC c)

theorem central_solution (c : Dyadic.Field2) :
    letI := scalars Γ u hu
    Events (observed Γ u hu) →
      ((∃ j, Solution u hu c j) ↔ ∀ n, NoCentral (observed Γ u hu) (M u hu c) n) := by
  letI := scalars Γ u hu
  intro split
  have h := contains_observed Γ u hu
  have a := experiment Γ u hu
  rw [solution_iff,← avoids_iff_good]
  exact central_test h.linear a.old h.rankClosed split (a.ordinary.has c) (a.keepC c)

open scoped Classical in
theorem coefficient_solution (c : Dyadic.Field2) :
    letI := scalars Γ u hu
    let D := observed Γ u hu
    let B := visible Γ u hu
    (Directions D (action Γ u hu) B ∨
      (Events D ∧ FullMass (ranked (model Γ u hu)) D (action Γ u hu) B)) →
      ((∃ j, Solution u hu c j) ↔ Transcendental B c) ∧
      (∀ n : ℕ, Density D (M u hu c) n ↔
        LinearIndependent B (fun i : Fin (n+1) => c^i.val)) ∧
      IsLeast {r : ℝ | ∃ P : Set (Bool → W u hu), D.has P ∧
        ScalarTable.dist (ranked (model Γ u hu)) P (ScalarTerms.graph (M u hu c)) = r}
        (if c ∈ B then 0 else 1) := by
  letI := scalars Γ u hu
  intro D B cert
  have h := contains_observed Γ u hu
  have a := experiment Γ u hu
  have named (b : B) : CentralPartition.Central D (action Γ u hu b.val) :=
    visible_central (a.keepC _) ((visible_iff Γ u hu b.val).mp b.property)
  have hx := a.ordinary.has c
  have keep : Preserves D (M u hu c) := a.keepC c
  have law : ExactColumns D (action Γ u hu) B c := by
    rcases cert with test|⟨split,mass⟩
    · exact test.exactColumns a.old h.rankClosed h.linear hx a.keepC
    have loc := (numerical_iff a.old h.rankClosed h.linear split named).mpr mass
    exact loc.exactColumns a.old h.rankClosed h.linear split named hx keep
  refine ⟨?_,fun _ => law.independent_iff a.old h.linear named hx keep,
    law.distance a.old h.rankClosed h.linear named hx keep⟩
  rw [solution_iff,← avoids_iff_good]
  exact law.avoidance a.old h.rankClosed h.linear named hx keep

#print axioms cyclic_solution
#print axioms central_solution
#print axioms coefficient_solution

end Graviterra.Gaussian.Seven
