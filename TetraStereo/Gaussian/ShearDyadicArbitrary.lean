import TetraStereo.Gaussian.ShearDyadicCompanion
import TetraStereo.Gaussian.HatField
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Graviterra — independence over every acting field of invariant coefficients

In particular the whole conclusion applies to *arbitrary* fields whose
operators are central in the arithmetic table. The argument uses neither
a concrete description of the center nor a lift for any field element.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTable ScalarTerms Polynomial

variable {V E K : Type} [AddCommGroup V] [Field K] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  (M : Setup H D C q U) (f : K →+* AddMonoid.End V)
  (hf : ∀ a, Coefficient H D (f a))

private lemma faithful {V K : Type} [AddCommGroup V] [Field K]
    (ρ : K →+* AddMonoid.End V) (a : K) (ha : a ≠ 0) : Injective (ρ a) := by
  have left : LeftInverse (ρ a⁻¹) (ρ a) := by
    intro x
    change (ρ a⁻¹ * ρ a) x = x
    rw [← _root_.map_mul,inv_mul_cancel₀ ha,_root_.map_one]
    rfl
  exact left.injective

private lemma eval_eq (p : K[X]) (Y : AddMonoid.End V) :
    p.eval₂ f Y = polynomial (d := p.natDegree) (fun i => f (p.coeff i.val)) Y := by
  rw [eval₂_eq_sum_range]
  exact (Fin.sum_univ_eq_sum_range (fun i => f (p.coeff i) * Y ^ i) _).symm

include M hf

theorem bijective (p : K[X]) (hp : p ≠ 0) :
    Bijective (p.eval₂ f (U 0) : AddMonoid.End V) := by
  rw [eval_eq]
  exact invertible _ M (fun i => hf _) (faithful f p.leadingCoeff (leadingCoeff_ne_zero.mpr hp))

theorem labelled (p : K[X]) : H.alg.has (ScalarTerms.graph
    (p.eval₂ f (U 0) : AddMonoid.End V)) := by
  rw [eval_eq]
  exact arithmetic _ M.ranks (fun i => (hf _).graph) (M.joint.has (.inr 0))

omit M hf in
private lemma fraction_graph {X Y Z : AddMonoid.End V}
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    (inj : Injective Y) (e : Y * Z = X) : H.alg.has (ScalarTerms.graph Z) := by
  have h := H.alg.drop (H.alg.cap
    (H.alg.pull (fun b : Bool => if b then none else some false) hx)
    (H.alg.pull (fun b : Bool => if b then none else some true) hy))
  convert h using 1
  ext u
  change Z (u false) = u true ↔ ∃ v, X (u false) = v ∧ Y (u true) = v
  rw [← e,← inj.eq_iff]
  exact ⟨fun he => ⟨_,he,rfl⟩,fun ⟨_,a,b⟩ => a.trans b.symm⟩

theorem extension :
    ∃ ρ : RatFunc K →+* AddMonoid.End V, ρ RatFunc.X = U 0 ∧
      (∀ a, ρ (RatFunc.C a) = f a) ∧ Family H (fun z => ρ z) := by
  have comm (a : K) : Commute (f a) (U 0 : AddMonoid.End V) :=
    AddMonoidHom.ext ((hf a).stable (U 0) (M.joint.has (.inr 0)) (M.keepU 0))
  let g := eval₂RingHom' f (U 0) comm
  obtain ⟨ρ,hρ⟩ := Hat.extend_scalars (RatFunc K) g (bijective M f hf)
  refine ⟨ρ,?_,?_,?_,?_,?_⟩
  · rw [← RatFunc.algebraMap_X,hρ]
    exact eval₂_X _ _
  · intro a
    rw [← RatFunc.algebraMap_C,hρ]
    exact eval₂_C _ _
  · intro z
    obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (nonZeroDivisors K[X]) z
    have hq := mem_nonZeroDivisors_iff_ne_zero.mp q.property
    rw [mul_comm] at he
    have e := congrArg ρ he
    rw [_root_.map_mul,hρ,hρ] at e
    exact fraction_graph (X := g p) (Y := g q) (labelled M f hf p) (labelled M f hf _)
      (bijective M f hf _ hq).1 e
  · exact fun a b => DFunLike.congr_fun ((Commute.all a b).map ρ).eq
  intro a b ne x e
  apply faithful ρ (a-b) (sub_ne_zero.mpr ne)
  rw [(ρ (a-b)).map_zero,_root_.map_sub]
  exact sub_eq_zero.mpr e

#print axioms bijective
#print axioms labelled
#print axioms extension

end Graviterra.Shear.OrbitTest
end
