import TetraStereo.Gaussian.TensorDetectionLawSharp
import TetraStereo.Gaussian.TensorDetectionRange

/-!
# Graviterra — exact order for operator observations in dimension at least two

At order m an m-atomic projector law is determined against all probability
laws. Every smaller order can fail even against another m-atomic law.
This theorem uses the endomorphisms of the actual algebraic tensor powers.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory
universe v
variable {I : Type v} [Fintype I] {m k : ℕ}

theorem expected_iff (μ ν : Measure (Projection I)) (n : ℕ) :
    expected μ n = expected ν n ↔ moment μ n = moment ν n := by
  constructor
  · intro h
    rw [expected,expected] at h
    simpa only [entries_operator] using congrArg (entries (Pi.basisFun ℝ I)) h
  exact fun h => congrArg (operator (Pi.basisFun ℝ I)) h

theorem paired [Nontrivial I] (hm : 0 < m) :
    ∃ (μ ν : Measure (Projection I)) (s t : Finset (Projection I)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      Atomic μ s ∧ Atomic ν t ∧ s.card = m ∧ t.card = m ∧ Disjoint s t ∧
      (∀ n, expected μ n = expected ν n ↔ n < m) := by
  classical
  obtain ⟨u,v,h⟩ := exists_pair_ne I
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let a : Fin (2*(r+1)) → ℝ := fun i => (i.val : ℝ)
  have inj : Function.Injective a := fun _ _ e => Fin.ext (Nat.cast_injective e)
  obtain ⟨μ,ν,s,t,pm,pn,ne,hs,ht,ps,pt,es,et,dis,_,eq⟩ :=
    prescribed (n := r) h a inj (Fintype.card_fin _)
  refine ⟨μ,ν,s,t,pm,pn,ne,⟨hs,ps⟩,⟨ht,pt⟩,es,et,dis,?_⟩
  exact fun n => (expected_iff μ ν n).trans ((eq n).trans Nat.lt_succ_iff.symm)

def Determines (I : Type v) [Fintype I] (m k : ℕ) : Prop :=
  ∀ (μ ν : Measure (Projection I)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Finset (Projection I)), (∀ᵐ x ∂μ, x ∈ s) → s.card ≤ m →
      expected μ k = expected ν k → μ = ν

theorem optimal (I : Type v) [Fintype I] [Nontrivial I] (hm : 0 < m) :
    Determines I m k ↔ m ≤ k := by
  constructor
  · intro unique
    by_contra! bad
    obtain ⟨μ,ν,s,t,pm,pn,ne,hs,_,es,_,_,eq⟩ := paired (I := I) hm
    exact ne (@unique μ ν pm pn s hs.support es.le ((eq k).mpr bad))
  intro le μ ν _ _ s hs size
  exact operator_recovery hs (size.trans le)

end Graviterra.TensorDetection.Law.Projection

#print axioms Graviterra.TensorDetection.Law.Projection.paired
#print axioms Graviterra.TensorDetection.Law.Projection.optimal
