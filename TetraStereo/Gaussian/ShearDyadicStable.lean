import TetraStereo.Gaussian.ShearDyadicField
import TetraStereo.Gaussian.HatFunctions
import TetraStereo.Gaussian.HatOperatorRank

/-!
# Graviterra — arithmetic graphs and scalar invariance for the larger field

Every nonzero rational function over the ordinary dyadic field preserves
each finite-arity hat stable under the original operator. The denominator
step uses preservation in both directions for an injective arithmetic lift.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Dyadic Polynomial Hat Function Set
variable {S : Hat.System} (B : Dyadic.Alphabet S) (T : Operators S) (h : Regular B T)

theorem action_injective : Injective (action B T h) := by
  letI := space_nontrivial S
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  letI : Nontrivial (AddMonoid.End (Space S)) :=
    ⟨1,0,fun he => hx (DFunLike.congr_fun he x)⟩
  exact (action B T h).injective

theorem action_graph (z : RatFunc Field2) :
    Named {u : Bool → Space S | action B T h z (u false) = u true} := by
  obtain ⟨p,q,hq,e⟩ := equation B T h z
  have hi := (integral_bij B T h q hq).1
  have he : {u : Bool → Space S | action B T h z (u false) = u true} =
      {u : Bool → Space S | integralEval B T p (u false) = integralEval B T q (u true)} := by
    ext u
    rw [mem_setOf_eq,mem_setOf_eq,← hi.eq_iff,← e]
    rfl
  rw [he]
  exact named_equation S _ _

variable {J : Type} (P : Label S J)

lemma scalar_keep (a : Int2) (x : J → Space S) (hx : x ∈ hat P) :
    integral B a ∘ x ∈ hat P := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨fun n w => (ev (B.depth n) a).val • f n w,
    fun n w => (P n).nsmul_mem (hf n w) _,rfl⟩

lemma polynomial_keep (keep : ∀ x ∈ hat P, liftEnd S T ∘ x ∈ hat P)
    (p : Int2[X]) : ∀ x ∈ hat P, integralEval B T p ∘ x ∈ hat P := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [integral_C]
    exact scalar_keep B P a
  | add p q hp hq =>
    rw [map_add]
    exact fun x hx => hat_add P (hp x hx) (hq x hx)
  | monomial k a ih =>
    rw [pow_succ,← mul_assoc,map_mul _ _ X,integral_X]
    exact fun x hx => ih _ (keep x hx)

variable [Fintype J]

theorem action_keep (keep : ∀ x ∈ hat P, liftEnd S T ∘ x ∈ hat P)
    (z : RatFunc Field2) (x : J → Space S) (hx : x ∈ hat P) :
    action B T h z ∘ x ∈ hat P := by
  obtain ⟨p,q,hq,e⟩ := equation B T h z
  have hi := (integral_bij B T h q hq).1
  refine (keep_iff_of_injective S (finiteEval B T q) P hi
    (polynomial_keep B T P keep q) _).mp ?_
  change (integralEval B T q * action B T h z) ∘ x ∈ hat P
  rw [e]
  exact polynomial_keep B T P keep p x hx

theorem action_fixed (keep : ∀ x ∈ hat P, liftEnd S T ∘ x ∈ hat P)
    (z : RatFunc Field2) (hz : z ≠ 0) :
    (fun x => action B T h z ∘ x) '' hat P = hat P := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact action_keep B T h P keep z x hx
  intro x hx
  refine ⟨_,action_keep B T h P keep z⁻¹ x hx,?_⟩
  funext i
  change (action B T h z * action B T h z⁻¹) (x i) = x i
  rw [← map_mul,mul_inv_cancel₀ hz,map_one]
  rfl

#print axioms action_injective
#print axioms action_graph
#print axioms polynomial_keep
#print axioms action_keep
#print axioms action_fixed

end Graviterra.Shear.DyadicLift
end
