import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Graviterra — the right regular action on vector-valued linear maps

Precomposition by right multiplication realizes any rational algebra.
If a member of this action commutes with every linear precomposition,
then that member is a rational scalar. The criterion needs just one
linear projection of the algebra onto the line through its identity.
-/

noncomputable section
namespace Graviterra.Hat.Dual

open Function Module

variable {V A : Type} [AddCommGroup V] [Module ℚ V] [Ring A] [Algebra ℚ A]

def pre (V : Type) [AddCommGroup V] [Module ℚ V]
    (L : Module.End ℚ A) : Module.End ℚ (A →ₗ[ℚ] V) where
  toFun f := f.comp L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def right (V : Type) [AddCommGroup V] [Module ℚ V]
    (A : Type) [Ring A] [Algebra ℚ A] : A →ₐ[ℚ] Module.End ℚ (A →ₗ[ℚ] V) where
  toFun a := pre V (LinearMap.mulRight ℚ a)
  map_zero' := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    change f (x * 0) = 0
    rw [mul_zero,map_zero]
  map_one' := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    exact congrArg f (mul_one x)
  map_add' a b := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    change f (x * (a+b)) = f (x*a) + f (x*b)
    rw [mul_add,map_add]
  map_mul' a b := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    exact congrArg f (mul_assoc x a b).symm
  commutes' q := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    change f (x * algebraMap ℚ A q) = q • f x
    rw [← Algebra.commutes,← Algebra.smul_def,map_smul]

variable (e : V ≃ₗ[ℚ] (A →ₗ[ℚ] V))

def act (L : Module.End ℚ A) : Module.End ℚ V :=
  e.symm.conjAlgEquiv ℚ (pre V L)

def embed : A →ₐ[ℚ] Module.End ℚ V :=
  (e.symm.conjAlgEquiv ℚ).toAlgHom.comp (right V A)

lemma act_apply (L : Module.End ℚ A) (x : V) (b : A) :
    e (act e L x) b = e x (L b) := by
  change e (e.symm (pre V L (e x))) b = _
  rw [e.apply_symm_apply]
  rfl

lemma embed_apply (a : A) (x : V) (b : A) :
    e (embed e a x) b = e x (b*a) := act_apply e (LinearMap.mulRight ℚ a) x b

lemma embed_as_pre (a : A) : embed e a = act e (LinearMap.mulRight ℚ a) := rfl

variable [Nontrivial V]

lemma separates (V : Type) [AddCommGroup V] [Module ℚ V] [Nontrivial V] {x y : A}
    (h : ∀ f : A →ₗ[ℚ] V, f x = f y) : x = y := by
  by_contra ne
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_eq_one ℚ (sub_ne_zero.mpr ne)
  have hz : φ.smulRight v (x-y) = 0 := by rw [map_sub,h,sub_self]
  rw [LinearMap.smulRight_apply,hφ,one_smul] at hz
  exact hv hz

theorem injective : Injective (embed e) := by
  intro a b he
  apply separates V
  intro f
  obtain ⟨x,rfl⟩ := e.surjective f
  have h := congrArg (fun t : Module.End ℚ V => e (t x) 1) he
  dsimp only at h
  rwa [embed_apply,embed_apply,one_mul,one_mul] at h

theorem forced_scalar [Nontrivial A] {a : A}
    (h : ∀ (L : Module.End ℚ A) (x : V), act e L (embed e a x) = embed e a (act e L x)) :
    ∃ q : ℚ, algebraMap ℚ A q = a := by
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : A) ≠ 0)
  let L := φ.smulRight (1 : A)
  have hL : L 1 = 1 := by simp [L,hφ]
  have ha : L a = a := by
    apply separates V
    intro f
    obtain ⟨x,rfl⟩ := e.surjective f
    have eq := congrArg (fun y => e y 1) (h L x)
    dsimp only at eq
    rw [act_apply,embed_apply,embed_apply,act_apply,hL,one_mul] at eq
    exact eq.symm
  refine ⟨φ a,?_⟩
  simpa only [L,LinearMap.smulRight_apply,Algebra.smul_def,mul_one] using ha

section
variable {I J : Type}

omit [Nontrivial V] in
lemma values (b : Basis J ℚ A) (P : Submodule ℚ (I → V))
    (f : I → A →ₗ[ℚ] V) (h : ∀ j, (fun i => f i (b j)) ∈ P) (a : A) :
    (fun i => f i a) ∈ P := by
  let F : A →ₗ[ℚ] (I → V) := LinearMap.pi f
  have hle : Submodule.span ℚ (Set.range b) ≤ P.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j
  rw [b.span_eq] at hle
  exact hle (show a ∈ (⊤ : Submodule ℚ A) from trivial)

omit [Nontrivial V] in
theorem preserve (b : Basis J ℚ A) (P : Submodule ℚ (I → V))
    (h : ∀ v : I → V, v ∈ P ↔ ∀ j, (fun i => e (v i) (b j)) ∈ P)
    (L : Module.End ℚ A) (x : I → V) (hx : x ∈ P) : act e L ∘ x ∈ P := by
  apply (h _).mpr
  intro j
  simp only [comp_apply,act_apply]
  exact values b P (fun i => e (x i)) ((h x).mp hx) _

end

#print axioms injective
#print axioms forced_scalar
#print axioms preserve

end Graviterra.Hat.Dual
