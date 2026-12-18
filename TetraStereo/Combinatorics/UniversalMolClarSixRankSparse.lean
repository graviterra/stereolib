import TetraStereo.Combinatorics.UniversalMolClarSixRankParameters

/-! # Encoding the full qubit tensor in one sparse polynomial
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial

variable {H I : Type*} [Fintype H] (F : (I → ℂ) →ₗ[ℂ] Curve.Vector H)

def tensor (H : Type*) [Fintype H] : Curve.Vector H →ₗ[ℂ] ℂ[X] where
  toFun x := ∑ v, monomial (code v) (x v)
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,smul_monomial]

theorem tensor_eq (x : Curve.Vector H) : tensor H x = ∑ v, monomial (code v) (x v) := rfl

theorem tensor_coeff (x : Curve.Vector H) (v : Curve.Word H) :
    (tensor H x).coeff (code v) = x v := by
  rw [tensor_eq,finset_sum_coeff,sum_eq_single v]
  · simp
  · intro u _ n
    simp [coeff_monomial,code_inj.ne n]
  simp

theorem tensor_inj : Function.Injective (tensor H) := by
  intro x y h
  funext v
  rw [←tensor_coeff x v,h,tensor_coeff]

def rep := (tensor H).comp F

theorem rep_sparse : Sparse H (LinearMap.range (rep F)) := by
  rintro _ ⟨P,⟨x,rfl⟩,u,rfl⟩
  let n := (rep F x).natDegree
  by_contra! h
  apply leadingCoeff_ne_zero.mpr u
  change (tensor H (F x)).coeff n = 0
  rw [tensor_eq,finset_sum_coeff]
  apply sum_eq_zero
  intro v _
  rw [coeff_monomial]
  exact if_neg (h v)

def kronecker (H : Type*) [Fintype H] (t : ℂ) : Rows H :=
  fun i b => t ^ (b.toNat * bitWeight i)

theorem tensor_eval (x : Curve.Vector H) (t : ℂ) :
    (tensor H x).eval t = response H x (kronecker H t) := by
  rw [tensor_eq,eval_finset_sum,response_at]
  apply sum_congr rfl
  intro v _
  rw [eval_monomial,mul_comm,code,←prod_pow_eq_pow_sum]
  rfl

theorem tensor_conj (x : Curve.Vector H) :
    mate (tensor H x) = tensor H (fun i => conj (x i)) := by
  simp [tensor_eq,mate,Polynomial.map_sum]

assert_kernel_only tensor_inj
assert_kernel_only rep_sparse
assert_kernel_only tensor_eval
assert_kernel_only tensor_conj
end
end TetraStereo.Clar.Six.Rank
