import TetraStereo.Combinatorics.UniversalOrbitFingerprintPoly

/-!
# Degree bounds for the coefficients in the second variable

The coefficient of s^i in the product over n rows of length d has
degree at most (n-i)(d-1) in t. The leading coefficient is one,
including for empty row collections and repeated roots.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
open Polynomial
noncomputable section

def bundle (xs : List (List ℝ)) : Polynomial (Polynomial ℝ) :=
  (xs.map fun x => X - C (code x)).prod

theorem bundle_cons (x : List ℝ) (xs : List (List ℝ)) :
    bundle (x::xs) = (X - C (code x)) * bundle xs := by
  simp only [bundle,List.map_cons,List.prod_cons]

theorem bundle_eval (xs : List (List ℝ)) (s t : ℝ) :
    ((bundle xs).map (evalRingHom t)).eval s = probe xs s t := by
  induction xs with
  | nil => simp [bundle,probe]
  | cons x xs ih =>
    rw [bundle_cons,Polynomial.map_mul,eval_mul,ih]
    simp [probe]

theorem bundle_monic (xs : List (List ℝ)) : (bundle xs).Monic := by
  induction xs with
  | nil => simp [bundle]
  | cons x xs ih => rw [bundle_cons]; exact (monic_X_sub_C _).mul ih

theorem bundle_degree (xs : List (List ℝ)) : (bundle xs).natDegree = xs.length := by
  induction xs with
  | nil => simp [bundle]
  | cons x xs ih =>
    rw [bundle_cons,natDegree_mul (monic_X_sub_C _).ne_zero (bundle_monic xs).ne_zero,
      natDegree_X_sub_C,ih,add_comm,List.length_cons]

theorem bundle_top (xs : List (List ℝ)) : (bundle xs).coeff xs.length = 1 := by
  rw [← bundle_degree xs]
  exact bundle_monic xs

theorem bundle_coeff_degree {xs : List (List ℝ)} {d : ℕ}
    (hx : ∀ x ∈ xs, x.length = d) (i : ℕ) :
    ((bundle xs).coeff i).natDegree ≤ (xs.length - i)*(d-1) := by
  induction xs generalizing i with
  | nil =>
    cases i <;> simp [bundle,coeff_one]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    have step : (code x * (bundle xs).coeff i).natDegree ≤ ((x::xs).length - i)*(d-1) := by
      by_cases h : i ≤ xs.length
      · rw [List.length_cons,Nat.succ_sub h,Nat.succ_mul,add_comm]
        exact natDegree_mul_le_of_le (hx.1 ▸ code_degree x) (ih hx.2 i)
      rw [coeff_eq_zero_of_natDegree_lt (by rw [bundle_degree]; omega : (bundle xs).natDegree < i)]
      simp
    rw [bundle_cons,sub_mul,coeff_sub,coeff_C_mul]
    apply (natDegree_sub_le _ _).trans
    apply max_le _ step
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_X_mul,List.length_cons,Nat.succ_sub_succ]
      exact ih hx.2 i

assert_kernel_only bundle_cons
assert_kernel_only bundle_eval
assert_kernel_only bundle_monic
assert_kernel_only bundle_degree
assert_kernel_only bundle_top
assert_kernel_only bundle_coeff_degree
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
