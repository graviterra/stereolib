import TetraStereo.Gaussian.HatArithmeticGaussLaw
import TetraStereo.Gaussian.ShearDyadicCompanion
import TetraStereo.Gaussian.ScalarMaximal

/-!
# Graviterra — Gauss rank formula on the original Gaussian shear

The leading-unit orbit argument applies to the full arithmetic center.
The shear therefore realizes the largest coefficient rank on every
central polynomial, including lists of nonzero nilpotent coefficients.
The formula also describes its literal image and kernel.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Content

open Filter Function

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

section
variable [Module ℚ (Space (Shear.gaussian I u hu))]

theorem shear_leading :
    Leading (coefficients (Shear.gaussian I u hu)) (Shear.shear I u hu) := by
  intro m a ha
  let G := Shear.gaussian I u hu
  let A : Fin (m+1) → AddMonoid.End (Space G) := fun i => coefficients G (a i)
  have M := Graviterra.Gaussian.experiment I u hu
  have htop : Injective (A (Fin.last m)) := ((core_unit _).mp ha).1
  have h := Shear.OrbitTest.invertible A M (fun i =>
    Shear.OrbitTest.admissible M.old (.inr (central_coefficient
      (gaussian_dyadic I u hu) (depth_diverges I u hu) (a i)))) htop
  apply Graviterra.Dyadic.unit_end
  change Bijective (Shear.OrbitTest.polynomial A (Shear.shear I u hu))
  simpa only [Graviterra.Cubic.orbit,pow_zero,pow_one] using h

theorem shear_formula : Formula (S := Shear.gaussian I u hu) (Shear.shear I u hu) :=
  formula (gaussian_dyadic I u hu) (depth_diverges I u hu) _
    (named_graph _ (Shear.stageShear I u hu)) (shear_leading I u hu)

end

theorem gaussian_polynomial_rank :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    Formula (S := G) (Shear.shear I u hu) := by
  let G := Shear.gaussian I u hu
  letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  exact shear_formula I u hu

#print axioms shear_leading
#print axioms shear_formula
#print axioms gaussian_polynomial_rank

end Graviterra.Hat.Arithmetic.Content
