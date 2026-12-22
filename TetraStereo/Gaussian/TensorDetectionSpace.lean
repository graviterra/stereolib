import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Graviterra — algebraic tensor spaces for independent composition

Start with the free module on tuples and quotient by the two usual
multilinearity relations in each slot. The pure-word map is multilinear,
spans the quotient, and every multilinear map into any module factors
uniquely through it. No dimension bound or fixed basis is used.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Function Set Finsupp
universe u v w z
variable (K : Type u) [CommRing K] (V : Type v) [AddCommGroup V] [Module K V]
  (I : Type w)

inductive Relation : ((I → V) →₀ K) → Prop
  | add [DecidableEq I] (x : I → V) (i : I) (a b : V) : Relation
      (single (update x i (a+b)) 1 - (single (update x i a) 1 + single (update x i b) 1))
  | smul [DecidableEq I] (x : I → V) (i : I) (r : K) (a : V) : Relation
      (single (update x i (r • a)) 1 - r • single (update x i a) 1)

def relations : Submodule K ((I → V) →₀ K) := Submodule.span K {x | Relation K V I x}

abbrev Tensor := ((I → V) →₀ K) ⧸ relations K V I

variable {V I}

def word : MultilinearMap K (fun _ : I => V) (Tensor K V I) where
  toFun x := (relations K V I).mkQ (single x 1)
  map_update_add' x i a b := by
    rw [← map_add,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Relation.add x i a b)
  map_update_smul' x i r a := by
    rw [← map_smul,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Relation.smul x i r a)

variable {K} {W : Type z} [AddCommGroup W] [Module K W]

def lift (f : MultilinearMap K (fun _ : I => V) W) : Tensor K V I →ₗ[K] W :=
  (relations K V I).liftQ (linearCombination K f) (by
    apply Submodule.span_le.mpr
    intro x hx
    change Relation K V I x at hx
    change linearCombination K f x = 0
    cases hx with
    | add x i a b =>
      rw [map_sub,map_add,linearCombination_single,linearCombination_single,
        linearCombination_single,one_smul,one_smul,one_smul,f.map_update_add,sub_self]
    | smul x i r a =>
      rw [map_sub,map_smul,linearCombination_single,linearCombination_single,one_smul,
        one_smul,f.map_update_smul,sub_self])

@[simp] theorem lift_word (f : MultilinearMap K (fun _ : I => V) W) (x : I → V) :
    lift f (word K x) = f x := by
  change linearCombination K f (single x 1) = _
  rw [linearCombination_single,one_smul]

theorem induction {p : Tensor K V I → Prop} (t : Tensor K V I) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : K) (x : I → V), p (a • word K x)) : p t := by
  refine Submodule.Quotient.induction_on _ t ?_
  intro q
  change p ((relations K V I).mkQ q)
  induction q using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | single x a =>
    have e : single x a = a • single x (1 : K) := by rw [smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul]
    exact smul a x

theorem word_span (K : Type u) [CommRing K] (V : Type v) [AddCommGroup V] [Module K V]
    (I : Type w) :
    Submodule.span K (range (word K : MultilinearMap K (fun _ : I => V) (Tensor K V I))) = ⊤ := by
  apply top_unique
  intro t _
  exact induction t (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun a x => Submodule.smul_mem _ a (Submodule.subset_span (mem_range_self x)))

theorem ext {L M : Tensor K V I →ₗ[K] W} (h : ∀ x : I → V, L (word K x) = M (word K x)) :
    L = M := by
  apply LinearMap.ext
  intro t
  induction t using induction with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul a x => rw [map_smul,map_smul,h x]

theorem universal (f : MultilinearMap K (fun _ : I => V) W) :
    ∃! L : Tensor K V I →ₗ[K] W, ∀ x, L (word K x) = f x :=
  ⟨lift f, lift_word f, fun _ h => ext fun x => (h x).trans (lift_word f x).symm⟩

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.word
#print axioms Graviterra.TensorDetection.lift_word
#print axioms Graviterra.TensorDetection.word_span
#print axioms Graviterra.TensorDetection.universal
