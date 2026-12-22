import TetraStereo.Gaussian.HatArithmeticBalls
import TetraStereo.Gaussian.HatArithmeticExtension

/-!
# Graviterra — self-injectivity of a spherically complete chain ring

The complementary value 1-v(a) supplies a scalar annihilator which
detects divisibility by a. Spherical completeness then handles arbitrary
families of equations, yielding the full module extension property.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Valued

open Extension

variable {R : Type} [CommRing R]
  (w : Valued R) (detect : ∀ a b, w.v a ≤ w.v b → a ∣ b)
  (full : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∃ x, w.v x = r)
  (sph : w.Spherical)

abbrev SelfInjective (R : Type) [CommRing R] := Extends R R

include w detect full sph

theorem scalar_tests : Tests R R where
  chain a b := (le_total (w.v a) (w.v b)).imp (detect a b) (detect b a)
  solve a b h := by
    obtain ⟨c,hc⟩ := full (1 - w.v a) (sub_nonneg.mpr (w.bounds a).2)
      (sub_le_self _ (w.bounds a).1)
    have e : c*a = 0 := (w.annihilator c a).mpr (by rw [hc,sub_add_cancel])
    have ht := (w.annihilator c b).mp (h c e)
    obtain ⟨y,hy⟩ := detect a b (by linarith only [ht,hc])
    exact ⟨y,hy.symm⟩
  joint a b hc := w.simultaneous sph a b hc

theorem self_injective : SelfInjective R :=
  (w.scalar_tests detect full sph).injective_module

#print axioms scalar_tests
#print axioms self_injective

end Graviterra.Hat.Arithmetic.Valued
