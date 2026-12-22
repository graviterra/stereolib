import TetraStereo.Gaussian.ScalarInvolutive
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Graviterra — the intrinsic constants relative to an acting field

For any field acting by additive endomorphisms, take the elements
commuting with all old preservers. These form a subfield. For a closed
diagram they are exactly the elements whose graphs are observations.
For raw cuts they are detected by intersections of finite constructions.
Both tests can be restricted to involutions.
-/

noncomputable section
namespace Graviterra.Reconstruction

open Function Hat ScalarTerms
variable {S : Hat.System} [Module ℚ (Space S)] {K : Type} [Field K]
  (B : K →+* AddMonoid.End (Space S)) (D : Old (Space S))

def coefficients : Subfield K where
  carrier := {a | CommutesWith D ℚ (B a)}
  zero_mem' := by
    rw [Set.mem_setOf_eq,map_zero]
    exact fun T _ _ => T.map_zero
  one_mem' := by
    rw [Set.mem_setOf_eq,map_one]
    exact fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb
    rw [Set.mem_setOf_eq,map_add]
    intro T ht x
    exact (map_add T _ _).trans (congrArg₂ (· + ·) (ha T ht x) (hb T ht x))
  neg_mem' := by
    intro a ha
    rw [Set.mem_setOf_eq,map_neg]
    intro T ht x
    exact (map_neg T _).trans (congrArg Neg.neg (ha T ht x))
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_setOf_eq,map_mul]
    intro T ht x
    exact (ha T ht _).trans (congrArg (B a) (hb T ht x))
  inv_mem' := by
    intro a ha
    by_cases hz : a = 0
    · rwa [hz,inv_zero,← hz]
    have e (x) : B a⁻¹ (B a x) = x := by
      change (B a⁻¹ * B a) x = x
      rw [← map_mul,inv_mul_cancel₀ hz,map_one]
      rfl
    have f (x) : B a (B a⁻¹ x) = x := by
      change (B a * B a⁻¹) x = x
      rw [← map_mul,mul_inv_cancel₀ hz,map_one]
      rfl
    intro T ht x
    apply (show LeftInverse (B a⁻¹) (B a) from e).injective
    rw [← ha T ht,f,f]

def asLinear (T : AddMonoid.End (Space S)) : End S where
  toFun := T
  map_add' := map_add T
  map_smul' := map_rat_smul T

variable {D} (inc : InAmbient (ambient S) D)

include inc in
theorem coefficient_fixed (a : K) :
    a ∈ coefficients B D ↔
      ∀ g ∈ endRing inc, g*g = 1 → Commute (asLinear (B a)) g :=
  (centralizer inc (asLinear (B a))).symm

include inc in
theorem coefficient_graph (lin : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (a : K) :
    a ∈ coefficients B D ↔ D.has (ScalarTerms.graph (B a)) :=
  commutant inc cl lin _

variable (R : Raw S)

theorem coefficient_raw (a : K) :
    a ∈ coefficients B R.finite ↔
      ScalarTerms.graph (B a) = meetsOf R.finite (ScalarTerms.graph (B a)) :=
  restricted_commutant R.inc R.lin _

theorem coefficient_completed (a : K) :
    a ∈ coefficients B R.completed ↔ R.completed.has (ScalarTerms.graph (B a)) :=
  R.completed_commutant _

theorem coefficient_le : coefficients B R.finite ≤ coefficients B R.completed := by
  intro a h T ht
  exact h T (fun {_} [_] {_} hp => ht (ScalarClosed.into _ _ hp))

#print axioms coefficients
#print axioms coefficient_fixed
#print axioms coefficient_graph
#print axioms coefficient_raw
#print axioms coefficient_completed
#print axioms coefficient_le

end Graviterra.Reconstruction
end
