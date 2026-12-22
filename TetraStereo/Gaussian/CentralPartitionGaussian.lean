import TetraStereo.Gaussian.CentralPartitionSeven
import TetraStereo.Gaussian.CentralPartitionConcentration

/-!
# Graviterra — two quantitative tests for the seven readings

For a transcendental target, failure of exchange forces a positive
binary obstruction, even in the smallest marked extension. This part
does not assume splittings. Under central splitting of invariant unary
labels, a single attained defect controls the power columns and the
real degree laws of all ordinary scalars. Its vanishing is not assumed.
-/

noncomputable section
namespace Graviterra.Gaussian.Seven
open Function Set Hat Shear ScalarTerms ScalarTable ScalarIteration CentralPartition
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

theorem field_obstruction (c : Dyadic.Field2) :
    letI := scalars Γ u hu
    let D := observed Γ u hu
    let B := visible Γ u hu
    Transcendental B c → (¬ ∃ j, Solution u hu c j) →
    ∀ L, InAmbient (ambient (model Γ u hu)) L → Extends L D →
      L.has (ScalarTerms.graph (M u hu c)) →
        Obstruction (ranked (model Γ u hu)) D L (action Γ u hu) B := by
  letI := scalars Γ u hu
  intro D B tr bad L hl inc old
  have h := contains_observed Γ u hu
  have a := experiment Γ u hu
  have named (b : B) : CentralPartition.Central D (action Γ u hu b.val) :=
    visible_central (a.keepC _) ((visible_iff Γ u hu b.val).mp b.property)
  rw [solution_iff,← avoids_iff_good,← all_iff a.old h.rankClosed h.linear
    (a.ordinary.has c) (a.keepC c)] at bad
  obtain ⟨n,fail⟩ := not_forall.mp bad
  exact marked_obstruction a.old hl inc named old a.keepC h.rankClosed h.linear
    (independent_of_transcendental tr _) fail

theorem field_stability :
    letI := scalars Γ u hu
    let D := observed Γ u hu
    let B := visible Γ u hu
    let S := ranked (model Γ u hu)
    Events D →
    ∃ d : ℝ, IsGreatest {z : ℝ | ∃ T : W u hu →+ W u hu, CentralPartition.Central D T ∧
      z = 1 - ∑' b : B, mass S (action Γ u hu) T b} d ∧
      (∀ L, InAmbient (ambient (model Γ u hu)) L → Extends L D →
        IsGreatest {z : ℝ | ∃ R A, Blind D L (action Γ u hu) B R A ∧ z = loss S R A} d) ∧
      ∀ c : Dyadic.Field2,
        (∀ n, LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) →
          potential D (M u hu c) n ≤ (n : ℝ)*d) ∧
        ∀ μ, RealDegree.Represents μ (History.curve D (M u hu c)) →
          (IsAlgebraic B c → 1-d ≤ μ.real {((minpoly B c).natDegree : ℝ)}) ∧
          (Transcendental B c → μ.real univ ≤ d) := by
  letI := scalars Γ u hu
  intro D B S ev
  have h := contains_observed Γ u hu
  have a := experiment Γ u hu
  have named (b : B) : CentralPartition.Central D (action Γ u hu b.val) :=
    visible_central (a.keepC _) ((visible_iff Γ u hu b.val).mp b.property)
  obtain ⟨d,top,binary,bd⟩ := stability a.old h.rankClosed h.linear ev named
  obtain ⟨w,great,atom⟩ := concentration a.old h.rankClosed h.linear ev named
  have e : w = d := great.unique top
  subst w
  refine ⟨d,top,binary,fun c => ⟨bd c (a.ordinary.has c) (a.keepC c),?_⟩⟩
  intro μ m
  rw [m.unique (History.real_law a.old h.rankClosed (a.keepC c))]
  exact atom c (a.ordinary.has c) (a.keepC c)

#print axioms field_obstruction
#print axioms field_stability

end Graviterra.Gaussian.Seven
