import TetraStereo.Gaussian.ColumnIntegralLaw
import TetraStereo.Gaussian.ColumnIntegralSimple

/-!
# Graviterra — identifying the intrinsic law with the local degree distribution

When the degree fibres are measurable and the measure is a probability,
the integrated bound is the transform of the pushforward distribution.
Identification with the intrinsic law holds precisely when the local
optima can be approached in mean, separately at each length.
-/

noncomputable section
namespace Graviterra.ColumnIntegral

open Set Hat ScalarTerms ScalarTable ScalarIteration MeasureTheory

variable {E : Type} [Field E]

theorem cost_degree (B : Subfield E) (c : E) (n : ℕ) :
    contribution B c n = cost (minpoly B c).natDegree n := by
  by_cases alg : IsAlgebraic B c
  · rw [contribution,if_pos alg,cost,
      if_neg (minpoly.natDegree_pos (isAlgebraic_iff_isIntegral.mp alg)).ne']
  have h : ¬ IsIntegral B c := mt isAlgebraic_iff_isIntegral.mpr alg
  rw [contribution,if_neg alg,cost,minpoly.eq_zero h,Polynomial.natDegree_zero,if_pos rfl]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Family Ω} {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X : Space S →+ Space S} {n : ℕ} {fields : Ω → Subfield E} {scalars : Ω → E}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (simple : ∀ᵐ ω ∂μ, SimpleAt (F.old ω) (F.op ω) (fields ω) (scalars ω))
  (hm : ∀ k, MeasurableSet {ω | (minpoly (fields ω) (scalars ω)).natDegree = k})

include hd cl l hx simple hm

theorem Compatible.measured (a : Compatible μ F D X n) :
    potential D X n ≤
      (law μ (fun ω => (minpoly (fields ω) (scalars ω)).natDegree) hm).transform n ∧
    (potential D X n =
      (law μ (fun ω => (minpoly (fields ω) (scalars ω)).natDegree) hm).transform n ↔
      Approaches μ F D X n (fun ω => contribution (fields ω) (scalars ω) n)) := by
  obtain ⟨hi,e⟩ := transform μ (fun ω => (minpoly (fields ω) (scalars ω)).natDegree) hm n
  simp_rw [← cost_degree] at hi e
  rw [← e]
  exact ⟨a.varying hd hx cl l simple hi,a.varying_exact hd hx cl l simple hi⟩

theorem measured_law_iff (keep : Preserves D X) (read : ∀ n, Compatible μ F D X n) :
    distribution hd cl l hx keep =
      law μ (fun ω => (minpoly (fields ω) (scalars ω)).natDegree) hm ↔
    ∀ n, Approaches μ F D X n (fun ω => contribution (fields ω) (scalars ω) n) := by
  constructor
  · intro eq n
    apply ((read n).measured hd cl l hx simple hm).2.mp
    rw [← eq,representation]
  intro h
  apply DegreeLaw.injective
  funext n
  rw [representation]
  exact ((read n).measured hd cl l hx simple hm).2.mpr (h n)

#print axioms cost_degree
#print axioms Compatible.measured
#print axioms measured_law_iff

end Graviterra.ColumnIntegral
end
