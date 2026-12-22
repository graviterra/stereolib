import TetraStereo.Gaussian.ScalarFractions
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Graviterra — lifting a rational function field through a local ring

When a family of residues is algebraically independent, arbitrary lifts
of those variables evaluate every nonzero polynomial to a unit. Hence
the entire rational function field embeds with these prescribed lifts.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function IsLocalRing MvPolynomial

variable {F R ι : Type} [Field F] [CommRing R] [IsLocalRing R]
  (f : F →+* R) (x : ι → R)

theorem polynomial_unit
    (h : letI := ((residue R).comp f).toAlgebra
         AlgebraicIndependent F (fun i => residue R (x i))) :
    ∀ p : MvPolynomial ι F, p ≠ 0 → IsUnit (eval₂Hom f x p) := by
  letI := ((residue R).comp f).toAlgebra
  intro p hp
  rw [← residue_ne_zero_iff_isUnit,map_eval₂Hom]
  intro he
  exact hp ((algebraicIndependent_iff.mp h) p he)

theorem rational_field
    (h : letI := ((residue R).comp f).toAlgebra
         AlgebraicIndependent F (fun i => residue R (x i))) :
    ∃ g : FractionRing (MvPolynomial ι F) →+* R, Injective g ∧
      ∀ p, g (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) p) =
        eval₂Hom f x p := by
  let g := ScalarFractions.extend (eval₂Hom f x) (polynomial_unit f x h)
  exact ⟨g,g.injective,ScalarFractions.extends_base _ _⟩

#print axioms polynomial_unit
#print axioms rational_field

end Graviterra.Hat.Arithmetic
