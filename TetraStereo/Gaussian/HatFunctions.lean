import TetraStereo.Gaussian.HatField
import TetraStereo.Gaussian.HatOperations
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra

/-!
# Graviterra — all rational functions act by actual arithmetic graphs

Clearing a denominator gives the graph equation of any rational function
in a regular operator. The denominator acts bijectively, so this is
exactly a graph. The argument works for the literal function quotient.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Polynomial
open scoped nonZeroDivisors

variable (S : System) (T : Operators S) (h : Regular S T)

theorem field_graph (q : RatFunc ℤ) :
    Named {u : Bool → Space S | fieldAction S T h q (u false) = u true} := by
  obtain ⟨⟨p,r⟩,he⟩ := IsLocalization.surj (nonZeroDivisors ℤ[X]) q
  change q * algebraMap ℤ[X] (RatFunc ℤ) r.val = algebraMap ℤ[X] (RatFunc ℤ) p at he
  rw [mul_comm] at he
  have hf := congrArg (fieldAction S T h) he
  rw [map_mul,fieldAction_poly,fieldAction_poly,liftEnd_aeval,liftEnd_aeval] at hf
  have hi := (liftEnd_bijective S _ (h r.val (mem_nonZeroDivisors_iff_ne_zero.mp r.property))).1
  have heq : {u : Bool → Space S | fieldAction S T h q (u false) = u true} =
      {u : Bool → Space S | liftEnd S (fun n => aeval (T n) p) (u false) =
        liftEnd S (fun n => aeval (T n) r.val) (u true)} := by
    ext u
    rw [mem_setOf_eq,mem_setOf_eq,← hi.eq_iff,← hf]
    rfl
  rw [heq]
  exact named_equation S _ _

lemma space_nontrivial : Nontrivial (Space S) := by
  by_contra h
  letI := not_nontrivial_iff_subsingleton.mp h
  have ht : un (⊤ : Label S Unit) = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (show 0 ∈ un _ from hat_zero _))
    exact fun _ _ => Subsingleton.elim _ _
  rw [un_zero_iff,dim_top] at ht
  simp at ht

lemma field_injective : Injective (fieldAction S T h) := by
  letI := space_nontrivial S
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  letI : Nontrivial (AddMonoid.End (Space S)) :=
    ⟨1,0,fun he => hx (DFunLike.congr_fun he x)⟩
  exact (fieldAction S T h).injective

local instance : CharZero (RatFunc ℤ) :=
  charZero_of_injective_algebraMap (RatFunc.algebraMap_injective ℤ)

/-- The same action, indexed by the conventional rational-function field ℚ(X). -/
lemma rat_x_transcendental : Transcendental ℚ (RatFunc.X : RatFunc ℤ) := by
  letI := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ℚ) (A := RatFunc ℤ)
    (Subsingleton.elim _ _)
  exact fun hx => RatFunc.transcendental_X
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ (RatFunc ℤ)).mpr hx)

def fromRationals : RatFunc ℚ →+* RatFunc ℤ :=
  IsFractionRing.lift (g := (aeval (R := ℚ) (RatFunc.X : RatFunc ℤ)).toRingHom)
    (transcendental_iff_injective.mp rat_x_transcendental)

lemma fromRationals_X : fromRationals RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, fromRationals, IsFractionRing.lift_algebraMap]
  exact aeval_X _

def functionAction : RatFunc ℚ →+* AddMonoid.End (Space S) :=
  (fieldAction S T h).comp fromRationals

theorem function_injective : Injective (functionAction S T h) :=
  (field_injective S T h).comp fromRationals.injective

theorem function_X : functionAction S T h RatFunc.X = liftEnd S T := by
  rw [functionAction,RingHom.comp_apply,fromRationals_X,fieldAction_X]

theorem function_graph (q : RatFunc ℚ) :
    Named {u : Bool → Space S | functionAction S T h q (u false) = u true} :=
  field_graph S T h (fromRationals q)

#print axioms field_graph
#print axioms field_injective
#print axioms function_injective
#print axioms function_X
#print axioms function_graph

end Graviterra.Hat
