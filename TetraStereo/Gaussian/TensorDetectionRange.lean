import TetraStereo.Gaussian.TensorDetectionAtoms
import TetraStereo.Gaussian.TensorDetectionPositive
import TetraStereo.Gaussian.TensorDetectionImages

/-!
# Graviterra — two kinds of recovery from one operator

At sufficiently high order, the image of a positive atomic moment
recovers exactly the maximal image subspaces. The operator itself
retains all the masses and all the atoms, even nested ones. The first
threshold counts maximal members and the second counts all atoms.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory Filter Set
universe v
variable {I : Type v} [Fintype I] {μ ν : Measure (Projection I)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s t : Finset (Projection I)} {n : ℕ}

def spaces (s : Finset (Projection I)) : Set (Submodule ℝ (I → ℝ)) :=
  (fun p => LinearMap.range (act p)) '' (s : Set (Projection I))

theorem orthogonal (n : ℕ) (p : Projection I) :
    Orthogonal (Pi.basisFun ℝ I) (action n p) := by
  refine ⟨?_, action_idempotent p⟩
  intro a b
  rw [action_entries,action_entries]
  exact Finset.prod_congr rfl fun _ _ => p.property.1 _ _

theorem weighted_range (w : Projection I → ℝ) (pos : ∀ p ∈ s, 0 < w p) (n : ℕ) :
    LinearMap.range (∑ x ∈ s, w x • action n x) = record (Fin n) (spaces s) := by
  rw [positive_range (fun p _ => orthogonal n p) pos]
  simp_rw [action,tensorMap_range]
  refine le_antisymm (iSup₂_le fun p hp => ?_) (record_le.mpr ?_)
  · exact member _ (mem_image_of_mem _ hp)
  rintro _ ⟨p,hp,rfl⟩
  exact le_iSup₂_of_le p hp le_rfl

structure Atomic (μ : Measure (Projection I)) (s : Finset (Projection I)) : Prop where
  support : ∀ᵐ x ∂μ, x ∈ s
  positive : ∀ x ∈ s, 0 < μ.real {x}

theorem Atomic.range (h : Atomic μ s) (n : ℕ) :
    LinearMap.range (expected μ n) = record (Fin n) (spaces s) := by
  rw [expected_atomic h.support]
  exact weighted_range _ h.positive n

theorem Atomic.based (h : Atomic μ s) : Based (spaces s) := by
  obtain ⟨x,hx⟩ := h.support.exists
  exact TensorDetection.based (s.finite_toSet.image _) ⟨_,x,hx,rfl⟩

theorem image_classification (h : Atomic μ s) (k : Atomic ν t)
    (hs : (peaks (spaces s)).ncard ≤ n) (ht : (peaks (spaces t)).ncard ≤ n) :
    LinearMap.range (expected μ n) = LinearMap.range (expected ν n) ↔
      peaks (spaces s) = peaks (spaces t) := by
  rw [h.range,k.range]
  exact degree_eq h.based k.based hs ht

theorem two_recoveries (h : Atomic μ s) (hs : s.card ≤ n) :
    (∀ C : Submodule ℝ (I → ℝ), power (Fin n) C ≤ LinearMap.range (expected μ n) ↔
      ∃ p ∈ s, C ≤ LinearMap.range (act p)) ∧
    (∀ ν : Measure (Projection I), IsProbabilityMeasure ν → expected μ n = expected ν n → μ = ν) := by
  refine ⟨?_,fun ν _ => operator_recovery h.support hs⟩
  intro C
  have size : (peaks (spaces s)).ncard ≤ n := by
    have f : (spaces s).Finite := s.finite_toSet.image _
    exact (ncard_le_ncard peaks_sub f).trans
      ((ncard_image_le (f := fun p => LinearMap.range (act p)) s.finite_toSet).trans
        (by simpa using hs))
  rw [h.range,TensorDetection.recover h.based size]
  exact ⟨fun ⟨_,⟨p,hp,rfl⟩,le⟩ => ⟨p,hp,le⟩,fun ⟨p,hp,le⟩ => ⟨_,⟨p,hp,rfl⟩,le⟩⟩

end Graviterra.TensorDetection.Law.Projection

#print axioms Graviterra.TensorDetection.Law.Projection.weighted_range
#print axioms Graviterra.TensorDetection.Law.Projection.Atomic.range
#print axioms Graviterra.TensorDetection.Law.Projection.image_classification
#print axioms Graviterra.TensorDetection.Law.Projection.two_recoveries
