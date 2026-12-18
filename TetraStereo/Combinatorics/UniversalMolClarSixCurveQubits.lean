import TetraStereo.Combinatorics.UniversalMolClarSixCurveParallel

/-! # Every qubit subspace gives a multilinear system of the same dimension
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Function
variable {J : Type*} [Fintype J]

abbrev Word (J : Type*) := J → Bool
abbrev Vector (J : Type*) := Word J → ℂ

def response (J : Type*) [Fintype J] : Vector J →ₗ[ℂ] Family J where
  toFun x := fun w => ∑ v : Word J, (∏ j, w j (v j)) * x v
  map_add' x y := by
    funext w
    simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    funext w
    simp [mul_left_comm,mul_sum]

theorem response_at (x : Vector J) (w : Rows J) :
    response J x w = ∑ v : Word J, (∏ j, w j (v j)) * x v := rfl

omit [Fintype J] in
def delta (v : Word J) : Rows J := fun j b => if v j = b then 1 else 0

theorem response_delta (x : Vector J) (v : Word J) : response J x (delta v) = x v := by
  rw [response_at,sum_eq_single v]
  · simp [delta]
  · intro w _ e
    obtain ⟨i,n⟩ := Function.ne_iff.mp e.symm
    rw [prod_eq_zero (mem_univ i) (by simp [delta,n]),zero_mul]
  simp

theorem response_inj (J : Type*) [Fintype J] : Function.Injective (response J) := by
  intro x y h
  funext v
  rw [←response_delta x v,h,response_delta]

theorem updated (v : Word J) (w : Rows J) (i : J) (r : Pair) :
    (∏ j, update w i r j (v j)) = r (v i) * ∏ j ∈ univ.erase i, w j (v j) := by
  rw [←mul_prod_erase _ _ (mem_univ i),update_self]
  congr 1
  exact prod_congr rfl fun j m => by rw [update_of_ne (mem_erase.mp m).1]

theorem response_multi (x : Vector J) : Multi (univ : Finset J).toList (response J x) := by
  constructor
  · intro u v e
    exact congrArg _ (funext (fun i => e i (by simp)))
  intro j _ w p q a b
  simp only [response_at,updated,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

assert_kernel_only response_inj
assert_kernel_only response_multi
end
end TetraStereo.Clar.Six.Curve
