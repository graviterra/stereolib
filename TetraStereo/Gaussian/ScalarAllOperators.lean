import TetraStereo.Gaussian.ScalarImplications
import TetraStereo.Gaussian.ScalarColumnExact
import TetraStereo.Gaussian.ScalarSingleCalibration
import TetraStereo.Gaussian.ScalarIntrinsic

/-!
# Graviterra — the whole arithmetic orbit of the shear on Gaussian vectors

For an arbitrary arithmetic candidate, a single list of unary score
comparisons characterizes membership in the vector orbit of the shear.
The same orbit can be recognized using one-way implications, embeddings
or unbounded lengths of power columns together with old preservation.
A joint swap is not asserted for a general candidate.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
section
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X U : Space S →+ Space S}

structure OrbitTests (D : Old (Space S)) (U X : Space S →+ Space S) : Prop where
  logical : SameOldOrbit D U X ↔ Includes D U X
  vectors : SameOldOrbit D U X ↔ Embeds D X U
  quotient : SameOldOrbit D U X ↔ Preserves D X ∧ Avoids D X
  comparison : SameOldOrbit D U X ↔ Preserves D X ∧ Vertical D X
  unbounded : SameOldOrbit D U X ↔ Preserves D X ∧ ∀ N, ∃ n ≥ N, Density D X n
  columns : SameOldOrbit D U X ↔ Preserves D X ∧ ∀ n, Density D X n
  scores : SameOldOrbit D U X ↔ Agrees (ranked S) D U X
  unary : SameOldOrbit D U X ↔ ScalarSingle.Unary (ranked S) D U X
  isometry : SameOldOrbit D U X ↔ ∃ g, ScalarSingle.Motion D U X g

theorem orbit_tests (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : OrbitTests D U X := by
  have a : SameOldOrbit D U X ↔ Preserves D X ∧ Avoids D X :=
    (same_iff_admissible hd l cl hu hx).trans
      ⟨fun h => ⟨h.keep,h.avoids⟩,fun h => ⟨hx,h.1,h.2⟩⟩
  exact ⟨same_iff_includes hd l cl hu hx,same_iff_embedding hd l cl hu hx,a,
    a.trans (and_congr_right (fun keep => (vertical_iff hd cl l hx keep).symm)),
    a.trans (and_congr_right (fun keep => (unbounded_iff hd cl l hx keep).symm)),
    a.trans (and_congr_right (fun keep => (all_iff hd cl l hx keep).symm)),
    same_iff_scores hd l cl hu hx,same_iff_unary hd l cl hu hx,
    same_iff_isometry hd l cl hu hx⟩

theorem catalogue (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
    (dense : ScalarTable.Dense (ranked S) D) :
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → Space S), (∀ n j, D.has (p n j)) ∧
      ∀ X : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph X) →
        OrbitTests D U X ∧ (SameOldOrbit D U X ↔ ∀ n j,
          value (ranked S) (p n j) U U = value (ranked S) (p n j) X X) := by
  obtain ⟨p,hp,f⟩ := ScalarSingle.classification hd l dense
  refine ⟨p,hp,?_⟩
  intro X hx
  have a := orbit_tests hd l cl hu hx
  exact ⟨a,a.isometry.trans (f U X hu.graph hx).symm⟩
end

namespace Seven

theorem arithmetic_orbit (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) :
    letI := scalars Γ u hu
    let D := observed Γ u hu
    let S := model Γ u hu
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → W u hu), (∀ n j, D.has (p n j)) ∧
      ∀ X : W u hu →+ W u hu, (ambient S).alg.has (ScalarTerms.graph X) →
        OrbitTests D (U u hu) X ∧ (SameOldOrbit D (U u hu) X ↔ ∀ n j,
          value (ranked S) (p n j) (U u hu) (U u hu) = value (ranked S) (p n j) X X) := by
  letI := scalars Γ u hu
  have h := contains_observed Γ u hu
  refine catalogue (experiment Γ u hu).old h.linear h.rankClosed ?_
    (ScalarGenerated.dense (data u hu (codes Γ)))
  simpa only [Cubic.orbit,pow_zero,pow_one] using admissible (experiment Γ u hu) h.linear

#print axioms orbit_tests
#print axioms catalogue
#print axioms arithmetic_orbit

end Seven
end Graviterra.Gaussian
end
