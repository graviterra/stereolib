import TetraStereo.Gaussian.PrimaryOrbitField
import TetraStereo.Gaussian.ScalarFractions

/-!
# Graviterra — the residual field from polynomial invertibility

On any invariant nonzero summand where nonzero polynomials in the
restricted operator are bijective, ScalarFractions gives the rational
action. We prove its coefficient compatibility and identify its
distinguished element with the original restriction. This specialization
uses the small universes of the fraction-field construction.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open Polynomial LinearMap ScalarFractions

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {T : Module.End K V} {G : Submodule K V}

abbrev RationalField (K : Type) [Field K] := FractionRing K[X]

namespace OrbitField

def rationalMap (H : Module.End K V)
    (unit : ∀ p : K[X], p ≠ 0 → IsUnit (aeval H p)) :
    RationalField K →ₐ[K] Module.End K V where
  toRingHom := extend (aeval H).toRingHom unit
  commutes' k := by
    change extend (aeval H).toRingHom unit (algebraMap K (RationalField K) k) = _
    rw [IsScalarTower.algebraMap_apply K K[X] (RationalField K),extends_base]
    exact (aeval H).commutes k

theorem at_generator (H : Module.End K V)
    (unit : ∀ p : K[X], p ≠ 0 → IsUnit (aeval H p)) :
    rationalMap H unit (algebraMap K[X] (RationalField K) X) = H :=
  by
    change extend (aeval H).toRingHom unit (algebraMap K[X] (RationalField K) X) = H
    rw [extends_base]
    exact aeval_X H

theorem restrict_eval (stable : ∀ x ∈ G, T x ∈ G) (p : K[X]) (x : G) :
    (aeval (T.restrict stable) p x).val = aeval T p x.val := by
  have pow (n : ℕ) : (((T.restrict stable)^n) x).val = (T^n) x.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' T,Module.End.mul_apply,Module.End.mul_apply]
      exact congrArg T ih
  rw [aeval_eq_sum_range,aeval_eq_sum_range]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,pow]

def of_units (ne : G ≠ ⊥) (stable : ∀ x ∈ G, T x ∈ G)
    (unit : ∀ p : K[X], p ≠ 0 → IsUnit (aeval (T.restrict stable) p)) :
    OrbitField T G (RationalField K) where
  t := algebraMap K[X] (RationalField K) X
  rep := rationalMap (T.restrict stable) unit
  acts x := by rw [at_generator]; rfl
  nonzero := ne
  free := by
    intro p hp
    rw [disjoint_iff]
    apply bot_unique
    intro x hx
    let y : G := ⟨x,hx.1⟩
    have z : aeval (T.restrict stable) p y = 0 :=
      Subtype.ext ((restrict_eval stable p y).trans (mem_ker.mp hx.2))
    have h := ((Module.End.isUnit_iff _).mp (unit p hp)).injective (z.trans (map_zero _).symm)
    exact congrArg Subtype.val h

end OrbitField
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.OrbitField.rationalMap
#print axioms Graviterra.Primary.Chain.OrbitField.restrict_eval
#print axioms Graviterra.Primary.Chain.OrbitField.of_units
