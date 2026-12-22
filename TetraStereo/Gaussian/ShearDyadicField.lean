import TetraStereo.Gaussian.ShearDyadicEval
import TetraStereo.Gaussian.ShearDyadicFractions

/-!
# Graviterra — the full rational-function action over the ordinary dyadic field

Once nonzero polynomials over the inverse-limit integer ring are invertible,
clearing denominators gives the same for the field. The resulting field of
operators is represented by fractions of finite-stage polynomial maps.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Dyadic Polynomial Hat Function
variable {S : Hat.System} (B : Dyadic.Alphabet S) (T : Operators S) (h : Regular B T)

include h in
theorem field_bij (p : Field2[X]) (hp : p ≠ 0) :
    Bijective (fieldEval B T p) := by
  obtain ⟨a,ha,q,hq⟩ := clear Int2 p
  have hn : q ≠ 0 := by
    intro e
    rw [e, Polynomial.map_zero] at hq
    exact nonzero_scaled Int2 ha hp hq.symm
  have hi := integral_bij B T h q hn
  rw [← field_base,hq,map_mul,field_C,ordinary_base] at hi
  exact (Bijective.of_comp_iff' (bij_end (integral_unit B a ha)) _).mp hi

include h in
/-- Explicit evaluation, before passing to a rational function. -/
theorem polynomial_bij (p : Field2[X]) (hp : p ≠ 0) :
    Bijective (p.eval₂ (ordinary B) (liftEnd S T) : AddMonoid.End (Space S)) :=
  field_bij B T h p hp

def action : RatFunc Field2 →+* AddMonoid.End (Space S) :=
  (extend_scalars (RatFunc Field2) (fieldEval B T) (field_bij B T h)).choose

lemma action_polynomial (p : Field2[X]) :
    action B T h (algebraMap Field2[X] (RatFunc Field2) p) = fieldEval B T p :=
  (extend_scalars (RatFunc Field2) (fieldEval B T) (field_bij B T h)).choose_spec p

theorem action_X : action B T h RatFunc.X = liftEnd S T := by
  rw [← RatFunc.algebraMap_X, action_polynomial, field_X]

theorem action_C (a : Field2) : action B T h (RatFunc.C a) = ordinary B a := by
  rw [← RatFunc.algebraMap_C,action_polynomial,field_C]

theorem action_bij (z : RatFunc Field2) (hz : z ≠ 0) :
    Bijective (action B T h z) := bij_end (IsUnit.map (action B T h) hz.isUnit)

theorem equation (z : RatFunc Field2) :
    ∃ p q : Int2[X], q ≠ 0 ∧
      integralEval B T q * action B T h z = integralEval B T p := by
  obtain ⟨p,q,hq,he⟩ := fraction Int2 z
  refine ⟨p,q,hq,?_⟩
  have eq := congrArg (action B T h) he
  rw [map_mul, action_polynomial,action_polynomial,field_base,field_base] at eq
  exact eq

#print axioms polynomial_bij
#print axioms action_X
#print axioms action_C
#print axioms action_bij
#print axioms equation

end Graviterra.Shear.DyadicLift
end
