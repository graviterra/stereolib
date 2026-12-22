import TetraStereo.Gaussian.TensorDetectionMeasure
import TetraStereo.Gaussian.TensorDetectionProjection
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Graviterra — recovery from a single product moment of projectors

Each projector is a symmetric idempotent array on a finite real coordinate
space. Rows and columns of the observed moment are words in that basis.
The measurable space is the one induced by the ambient Euclidean coordinates.
Every product appearing below is integrable for every probability measure.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Filter
universe v u

theorem integrable_products {Ω : Type u} [MeasurableSpace Ω] {J : Type v} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : J → Ω → ℝ}
    (hm : ∀ j, Measurable (G j)) (hb : ∀ x j, |G j x| ≤ 1) (a : Fin n → J) :
    Integrable (∏ i, G (a i)) μ := by
  have h : Measurable (∏ i, G (a i)) := by
    simp_rw [show (∏ i, G (a i)) = (fun x => ∏ i, G (a i) x) from
      funext fun x => Finset.prod_apply _ _ _]
    exact Finset.measurable_prod _ fun i _ => hm _
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' h.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, Finset.prod_apply, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hb _ _)

namespace Projection
variable {I : Type v} [Fintype I] {s : Finset (Projection I)} {n : ℕ}

/-- Matrix of the order-`n` moment, with one projector shared by all slots. -/
def moment (μ : Measure (Projection I)) (n : ℕ) :
    Matrix (Fin n → I) (Fin n → I) ℝ :=
  Matrix.of fun a b => ∫ x, ∏ j, x.val (a j) (b j) ∂μ

theorem measurable_entry (a : I × I) : Measurable (entry a) :=
  (measurable_pi_apply a.2).comp ((measurable_pi_apply a.1).comp measurable_subtype_coe)

theorem admissible (μ : Measure (Projection I)) [IsProbabilityMeasure μ] (a : Fin n → I × I) :
    Integrable (∏ i, entry (a i)) μ :=
  integrable_products μ measurable_entry (fun x j => bounded x j.1 j.2) a

variable {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem read_entries (h : moment μ n = moment ν n) :
    Products entry (agreement μ ν) n := by
  intro a
  refine ⟨admissible μ a, admissible ν a, ?_⟩
  simp only [Finset.prod_apply]
  exact congrArg (fun M : Matrix (Fin n → I) (Fin n → I) ℝ =>
    M (fun i => (a i).1) (fun i => (a i).2)) h

/-- A bound on the first support suffices. The second law is arbitrary. -/
theorem recover (support : ∀ᵐ x ∂μ, x ∈ s) (size : s.card ≤ n)
    (h : moment μ n = moment ν n) : μ = ν :=
  Law.unique (expansion I) (exposes I) exposed_affine support size (read_entries h)

end Projection
end Graviterra.TensorDetection.Law

#print axioms Graviterra.TensorDetection.Law.integrable_products
#print axioms Graviterra.TensorDetection.Law.Projection.read_entries
#print axioms Graviterra.TensorDetection.Law.Projection.recover
