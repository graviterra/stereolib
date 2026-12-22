import TetraStereo.Gaussian.ProbeRational
import TetraStereo.Gaussian.ScalarDyadic
import Mathlib.Algebra.CharP.Algebra

/-!
# Graviterra — coefficient extension preserves the projective test

Extending the ground field preserves and reflects equality modulo
nonzero constants. In particular the rational identity test obtained
by restriction from the ordinary dyadic field is exactly the test over ℚ.
-/

noncomputable section
namespace Graviterra.Probe

open Shear.CubicFunction Polynomial
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [Field L] (f : K →+* L)

def base : RatFunc K →+* RatFunc L :=
  IsFractionRing.lift (g := (algebraMap L[X] (RatFunc L)).comp (mapRingHom f))
    ((RatFunc.algebraMap_injective L).comp (Polynomial.map_injective f f.injective))

lemma base_poly (p : K[X]) :
    base f (algebraMap K[X] (RatFunc K) p) = algebraMap L[X] (RatFunc L) (p.map f) := by
  rw [base,IsFractionRing.lift_algebraMap]
  rfl

theorem base_C (c : K) : base f (RatFunc.C c) = RatFunc.C (f c) := by
  rw [← RatFunc.algebraMap_C,base_poly,map_C,RatFunc.algebraMap_C]

theorem base_X : base f RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X,base_poly,map_X,RatFunc.algebraMap_X]

theorem base_cube (i : ℕ) (a : RatFunc K) :
    base f (variablePower i a) = variablePower i (base f a) := by
  have he : (base f).comp (variablePower i) = (variablePower i).comp (base f) := by
    apply IsLocalization.ringHom_ext K[X]⁰
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,RatFunc.algebraMap_C,variablePower_C,base_C]
    simp only [RingHom.comp_apply,RatFunc.algebraMap_X,variablePower_X,base_X,map_pow]
  exact DFunLike.congr_fun he a

theorem base_same (a b : RatFunc K) : Same (base f a) (base f b) ↔ Same a b := by
  unfold Same
  rw [← map_div₀]
  constructor
  · rintro ⟨c,h⟩
    by_contra ne
    have nc : Nonconstant (a/b) := fun d e => ne ⟨d,e⟩
    apply (one_ne_zero : (1:ℕ) ≠ 0)
    apply orbit_injective nc
    apply (base f).injective
    simp only [base_cube,h,variablePower_C]
  rintro ⟨c,e⟩
  exact ⟨f c,by rw [e,base_C]⟩

def rationalBase : RatFunc ℚ →+* RatFunc Dyadic.Field2 :=
  base (algebraMap ℚ Dyadic.Field2)

theorem rational_same (a b : RatFunc ℚ) : Same (rationalBase a) (rationalBase b) ↔ Same a b :=
  base_same _ _ _

#print axioms base_C
#print axioms base_X
#print axioms base_cube
#print axioms base_same
#print axioms rational_same

end Graviterra.Probe
