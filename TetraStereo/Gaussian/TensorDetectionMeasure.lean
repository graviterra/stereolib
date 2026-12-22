import TetraStereo.Gaussian.TensorDetectionInterpolation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Graviterra — uniqueness against unrestricted probability measures

Equality of one order implies agreement on the linear space generated
by its coordinates. Nonnegative exposing products force both measures
onto the given finite set. On that set we can interpolate every event
indicator and hence recover the measure. No support-size hypothesis
is placed on the competing measure.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Filter Set
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {J : Type v} {n : ℕ}
  {D : Ω → Ω → ℝ} {G : J → Ω → ℝ} {s : Finset Ω}

def agreement (μ ν : Measure Ω) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | Integrable f μ ∧ Integrable f ν ∧ (∫ x, f x ∂μ) = ∫ x, f x ∂ν}
  zero_mem' := ⟨integrable_zero _ _ _,integrable_zero _ _ _,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,kf,ef⟩ ⟨hg,kg,eg⟩
    exact ⟨hf.add hg,kf.add kg,by rw [integral_add' hf hg,integral_add' kf kg,ef,eg]⟩
  smul_mem' := by
    rintro c f ⟨hf,kf,ef⟩
    refine ⟨hf.smul c,kf.smul c,?_⟩
    simp only [Pi.smul_apply,integral_smul,ef]

variable {μ ν : Measure Ω}

theorem force_support (h : Exposes D) (support : ∀ᵐ x ∂μ, x ∈ s)
    (eq : (∏ a ∈ s, D a) ∈ agreement μ ν) : ∀ᵐ x ∂ν, x ∈ s := by
  have z : (∏ a ∈ s, D a) =ᵐ[μ] 0 :=
    support.mono fun x hx => (h.support s x).mpr hx
  have u := (integral_eq_zero_iff_of_nonneg (h.positive s) eq.1).mpr z
  have v := (integral_eq_zero_iff_of_nonneg (h.positive s) eq.2.1).mp (eq.2.2.symm.trans u)
  exact v.mono fun x hx => (h.support s x).mp hx

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem agreement_one : (1 : Ω → ℝ) ∈ agreement μ ν :=
  ⟨integrable_const _,integrable_const _,by simp⟩

theorem unique_of_tests (h : Exposes D) (support : ∀ᵐ x ∂μ, x ∈ s)
    (obs : ∀ t ⊆ s, (∏ a ∈ t, D a) ∈ agreement μ ν) : μ = ν := by
  have other := force_support h support (obs s (Finset.Subset.refl _))
  apply Measure.ext
  intro U hu
  obtain ⟨f,hf,e⟩ := h.interpolate s obs (U.indicator 1)
  have a : f =ᵐ[μ] U.indicator 1 := support.mono e
  have b : f =ᵐ[ν] U.indicator 1 := other.mono e
  have eq := (integral_congr_ae a).symm.trans (hf.2.2.trans (integral_congr_ae b))
  rw [integral_indicator_one hu,integral_indicator_one hu,measureReal_eq_measureReal_iff] at eq
  exact eq

theorem unique (quad : Expanded G) (h : Exposes D) (tests : ∀ x, D x ∈ affine G)
    (support : ∀ᵐ x ∂μ, x ∈ s) (size : s.card ≤ n)
    (obs : Products G (agreement μ ν) n) : μ = ν :=
  unique_of_tests h support fun t ht =>
    obs.tests agreement_one quad tests t ((Finset.card_le_card ht).trans size)

end Graviterra.TensorDetection.Law

#print axioms Graviterra.TensorDetection.Law.force_support
#print axioms Graviterra.TensorDetection.Law.unique_of_tests
#print axioms Graviterra.TensorDetection.Law.unique
