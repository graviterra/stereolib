import TetraStereo.Combinatorics.UniversalMolClarSixMasterStart

/-! # Divided differences of finite coefficient lists
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial

def kernel : ℕ → ℂ → ℂ → ℂ
  | 0,_,_ => 0
  | n+1,x,y => y^n + x*kernel n x y

theorem kernel_mul (n : ℕ) (x y : ℂ) :
    (y-x)*kernel n x y = y^n-x^n := by
  induction n with
  | zero => simp [kernel]
  | succ n h =>
    rw [kernel,pow_succ,pow_succ]
    linear_combination x*h

theorem kernel_zero (n : ℕ) : kernel n 0 0 = if n = 1 then 1 else 0 := by
  rcases n with _|_|n
  · simp [kernel]
  · simp [kernel]
  simp [kernel]

variable {D : Type*} [TopologicalSpace D] {n : ℕ}
  {U : D → Boxed n} {Z : D → ℂ}

theorem kernel_cont (n : ℕ) (a : Continuous Z) :
    Continuous (fun x => kernel n (Z x) (conj (Z x))) := by
  induction n with
  | zero => exact continuous_const
  | succ n h =>
    simp only [kernel]
    exact ((show Continuous (fun x => conj (Z x)) from a.star).pow n).add (a.mul h)

def gap (u : Boxed n) (z : ℂ) :=
  ∑ i, ((u i).val : ℂ) * kernel i.val z (conj z)

theorem gap_cont (h : Continuous U) (a : Continuous Z) :
    Continuous (fun x => gap (U x) (Z x)) :=
  continuous_finset_sum _ fun i _ =>
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      ((continuous_apply i).comp h))).mul (kernel_cont _ a)

theorem gap_mul (u : Boxed n) (z : ℂ) :
    (conj z - z)*gap u z = (body u).eval (conj z) - (body u).eval z := by
  rw [gap,mul_sum,body_eval,body_eval,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,kernel_mul,mul_sub]

theorem gap_zero (u : Boxed n) : gap u 0 = (body u).coeff 1 := by
  rw [gap,body,finset_sum_coeff]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_zero,kernel_zero,coeff_C_mul,coeff_X_pow,eq_comm (a := (1:ℕ))]

assert_kernel_only gap_mul
assert_kernel_only gap_zero
end
end TetraStereo.Clar.Six.Master
