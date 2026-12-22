import TetraStereo.Gaussian.TensorDetectionOperator

/-!
# Graviterra — atomic weights and integral operator moments

A full-measure finite set suffices for a finite-sum formula. The weights
are the actual singleton masses. No enumeration or irredundancy condition
is required for the integral identity.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Filter Set
universe u v

theorem integral_atoms {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset Ω}
    (h : ∀ᵐ x ∂μ, x ∈ s) (f : Ω → ℝ) :
    (∫ x, f x ∂μ) = ∑ a ∈ s, μ.real {a} * f a := by
  let g (a : Ω) : Ω → ℝ := ({a} : Set Ω).indicator (fun _ => f a)
  have eq : f =ᵐ[μ] fun x => ∑ a ∈ s, g a x := by
    refine h.mono ?_
    intro x hx
    change f x = ∑ a ∈ s, g a x
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [g]
    intro a _ ha
    simp [g,Ne.symm ha]
  have hi (a : Ω) : Integrable (g a) μ :=
    (integrable_const (f a)).indicator (measurableSet_singleton a)
  rw [integral_congr_ae eq,integral_finset_sum s (fun a _ => hi a)]
  exact Finset.sum_congr rfl fun a _ => integral_indicator_const (f a) (measurableSet_singleton a)

namespace Projection
variable {I : Type v} [Fintype I] {μ : Measure (Projection I)} [IsProbabilityMeasure μ]
  {s : Finset (Projection I)}

theorem expected_atomic (support : ∀ᵐ x ∂μ, x ∈ s) (n : ℕ) :
    expected μ n = ∑ x ∈ s, μ.real {x} • action n x := by
  refine (expected_unique μ _ ?_).symm
  intro a b
  rw [integral_atoms support]
  change coeff (Pi.basisFun ℝ I) a ((∑ x ∈ s, μ.real {x} • action n x)
    (letter (Pi.basisFun ℝ I) b)) = _
  rw [LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [LinearMap.smul_apply,map_smul]
  rfl

end Projection
end Graviterra.TensorDetection.Law

#print axioms Graviterra.TensorDetection.Law.integral_atoms
#print axioms Graviterra.TensorDetection.Law.Projection.expected_atomic
