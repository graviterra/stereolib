import TetraStereo.Gaussian.RealDegreeProfile
import TetraStereo.Gaussian.RealDegreeKernel
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Graviterra — unique real degree measure of a convex profile

The subprobability on the real line is supported on [1,∞). Its mass
on each closed left ray is the profile's right derivative. The remaining
probability is assigned to the point at infinity.
-/

noncomputable section
namespace Graviterra.RealDegree
open MeasureTheory Set

variable {μ ν : Measure ℝ} {f : ℝ → ℝ}

theorem Represents.cumulative (h : Represents μ f) (x : ℝ) :
    μ.real (Iic x) = right f x := by
  letI := h.finite
  have e : f = transform μ := funext h.formula
  rw [e]
  exact ((derivative h.support x).derivWithin (uniqueDiffWithinAt_Ioi x)).symm

theorem Represents.unique (h : Represents μ f) (k : Represents ν f) : μ = ν := by
  letI := h.finite
  letI := k.finite
  apply Measure.ext_of_Iic
  intro x
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic x)),
    ← ENNReal.ofReal_toReal (measure_ne_top ν (Iic x))]
  exact congrArg ENNReal.ofReal ((h.cumulative x).trans (k.cumulative x).symm)

theorem Profile.represents (h : Profile f) : Represents h.cdf.measure f := by
  letI : IsFiniteMeasure h.cdf.measure := ⟨h.total.trans_lt ENNReal.one_lt_top⟩
  refine ⟨h.support,h.total,?_⟩
  intro x
  change f x = transform h.cdf.measure x
  rcases le_total x 1 with a|a
  · exact (h.vanish _ a).trans (RealDegree.zero h.support a).symm
  refine eq_of_has_deriv_right_eq (a := 1) (b := x) (f' := right f)
    (fun y _ => (h.derivative y).Ici_of_Ioi) ?_ h.continuous.continuousOn
    (RealDegree.continuous h.support).continuousOn
    ((h.vanish _ le_rfl).trans (RealDegree.zero h.support le_rfl).symm) x ⟨a,le_rfl⟩
  intro y _
  rw [← h.distribution y]
  exact (RealDegree.derivative h.support y).Ici_of_Ioi

theorem Profile.representation (h : Profile f) : ∃! μ : Measure ℝ, Represents μ f :=
  ⟨_,h.represents,fun _ k => k.unique h.represents⟩

#print axioms Represents.cumulative
#print axioms Represents.unique
#print axioms Profile.represents
#print axioms Profile.representation

end Graviterra.RealDegree
end
