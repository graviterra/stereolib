import TetraStereo.Gaussian.ScalarRealPoint
import TetraStereo.Gaussian.ScalarRealMaximum
import TetraStereo.Gaussian.ScalarAllOperators
import TetraStereo.Gaussian.ScalarTranscendence

/-!
# Graviterra — one real law for each marked Gaussian operator

The theorem is on the original seven-reading space and uses every
observed predicate. An additional total map must have an arithmetic
graph and preserve the old diagram. No center computation or simple
decomposition is assumed.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration MeasureTheory

section
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X U : Space S →+ Space S}

structure MarkedLaw (D : Old (Space S)) (U X : Space S →+ Space S)
    (μ : Measure ℝ) : Prop where
  represents : RealDegree.Represents μ (History.curve D X)
  optimal : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0:ℝ) 1 → ∀ (J : Type) [Fintype J],
    IsGreatest {v : ℝ | ∃ P : Set (Index (n+1) J → Space S), D.has P ∧ profit X t P = v}
      ((Fintype.card J : ℝ)*(∫ d, max (((n:ℝ)+1+t)-d) 0 ∂μ))
  integer : ∀ n : ℕ, potential D X n = ∫ d, max (((n:ℝ)+1)-d) 0 ∂μ
  onset : ∀ q : ℝ, μ (Iio q) = 0 ↔ q * rate D X ≤ 1
  named : D.has (ScalarTerms.graph X) ↔ μ = Measure.dirac 1
  nearest : IsLeast {a : ℝ | ∃ P : Set (Bool → Space S), D.has P ∧
    ScalarTable.dist (ranked S) P (ScalarTerms.graph X) = a}
      (1 - ∫ d, max (2-d) 0 ∂μ)
  vectors : SameOldOrbit D U X ↔ μ = 0
  scores : Agrees (ranked S) D U X ↔ μ = 0
  no_prediction : rate D X = 0 ↔ μ = 0

theorem unique_law (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X) :
    ∃! μ, MarkedLaw D U X μ := by
  have h := History.real_law hd cl keep
  have a := History.avoids_iff hd cl l hx keep
  have b := orbit_tests hd l cl hu hx
  have g : SameOldOrbit D U X ↔ History.law D X hd cl keep = 0 :=
    b.quotient.trans ⟨fun h => a.mp h.2,fun e => ⟨keep,a.mpr e⟩⟩
  refine ⟨_,⟨h,?_,?_,History.first_mass hd cl l hx keep hu,
    History.graph_iff hd cl l hx keep,History.distance hd cl l hx keep,
    g,b.scores.symm.trans g,(rate_zero hd cl l hu hx keep).trans a⟩,
    fun _ c => c.represents.unique h⟩
  · intro n t ht J _
    rw [← h.formula]
    exact History.optimal_width hd cl l hx keep ht n J
  intro n
  exact (History.integer hd cl hx keep l n).symm.trans (h.formula _)

end

namespace Seven
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

theorem marked :
    letI := scalars Γ u hu
    ∀ X : W u hu →+ W u hu, (ambient (model Γ u hu)).alg.has (ScalarTerms.graph X) →
      Preserves (observed Γ u hu) X → ∃! μ, MarkedLaw (observed Γ u hu) (U u hu) X μ := by
  letI := scalars Γ u hu
  intro X hx keep
  have h := contains_observed Γ u hu
  refine Gaussian.unique_law (experiment Γ u hu).old h.linear h.rankClosed ?_ hx keep
  simpa only [Cubic.orbit,pow_zero,pow_one] using admissible (experiment Γ u hu) h.linear

theorem ordinary (c : Dyadic.Field2) :
    letI := scalars Γ u hu
    ∃! μ, MarkedLaw (observed Γ u hu) (U u hu) (M u hu c) μ ∧
      (c ∈ visible Γ u hu ↔ μ = Measure.dirac 1) ∧
      (μ = 0 → Transcendental (visible Γ u hu) c) := by
  letI := scalars Γ u hu
  obtain ⟨μ,h,uniq⟩ := marked u hu (M u hu c) ((experiment Γ u hu).ordinary.has c)
    ((experiment Γ u hu).keepC c)
  exact ⟨μ,⟨h,(visible_iff Γ u hu c).trans h.named,
    fun e => visible_transcendental Γ u hu (h.vectors.mpr e)⟩,fun _ a => uniq _ a.1⟩

#print axioms Gaussian.unique_law
#print axioms marked
#print axioms ordinary

end Seven
end Graviterra.Gaussian
end
