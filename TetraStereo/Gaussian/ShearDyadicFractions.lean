import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Graviterra — clearing all denominators of a rational function

For any integral domain D and field of fractions K, a rational function
over K can be written with numerator and denominator both in D[X].
This lets a graph in the quotient be tested by a single stage equation.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Polynomial
open scoped nonZeroDivisors

variable (D : Type) [CommRing D] [IsDomain D] {K : Type} [Field K]
  [Algebra D K] [IsFractionRing D K]

theorem clear (p : K[X]) :
    ∃ a : D, a ≠ 0 ∧ ∃ q : D[X], q.map (algebraMap D K) = C (algebraMap D K a) * p := by
  obtain ⟨a,ha⟩ := IsLocalization.integerNormalization_map_to_map D⁰ p
  refine ⟨a.val,mem_nonZeroDivisors_iff_ne_zero.mp a.property,
    IsLocalization.integerNormalization D⁰ p,?_⟩
  rw [ha]
  ext i
  rw [coeff_smul,coeff_C_mul,Algebra.smul_def]

omit [IsDomain D] in
lemma nonzero_scaled {a : D} (ha : a ≠ 0) {p : K[X]} (hp : p ≠ 0) :
    C (algebraMap D K a) * p ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr fun h => ha
    (IsFractionRing.injective D K (h.trans (map_zero _).symm))) hp

theorem fraction (z : RatFunc K) :
    ∃ p q : D[X], q ≠ 0 ∧
      algebraMap K[X] (RatFunc K) (q.map (algebraMap D K)) * z =
      algebraMap K[X] (RatFunc K) (p.map (algebraMap D K)) := by
  obtain ⟨⟨u,v⟩,h⟩ := IsLocalization.surj K[X]⁰ z
  obtain ⟨a,ha,p,hp⟩ := clear D u
  obtain ⟨b,hb,q,hq⟩ := clear D v.val
  have hq' : q ≠ 0 := by
    intro e
    rw [e, Polynomial.map_zero] at hq
    exact nonzero_scaled D hb (mem_nonZeroDivisors_iff_ne_zero.mp v.property) hq.symm
  refine ⟨C b * p,C a * q,mul_ne_zero (C_ne_zero.mpr ha) hq',?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,hp,hq,map_mul,map_mul,
    map_mul,map_mul]
  change z * algebraMap K[X] (RatFunc K) v.val = algebraMap K[X] (RatFunc K) u at h
  rw [← h]
  ac_rfl

#print axioms clear
#print axioms fraction

end Graviterra.Shear.DyadicLift
end
