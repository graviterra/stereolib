import TetraStereo.Combinatorics.UniversalPoly

/-!
# Specialization of derivatives and leading coefficients

The list length bounds degree without any hypotheses. A nonzero
specialized top coefficient makes the degree exact. A zero one
can be dropped without changing the specialized polynomial.
-/

namespace TetraStereo.Combinatorics.Universal

open Polynomial

namespace UP

variable {α : Type}

theorem derivFrom_length (n : ℕ) (p : UP α) : (derivFrom n p).length = p.length := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih => simp [derivFrom,ih]

theorem deriv_length (p : UP α) : (deriv p).length = p.length - 1 := by
  simp [deriv,derivFrom_length]

theorem spec_derivFrom (ρ : α → ℝ) (n : ℕ) (p : UP α) :
    spec ρ (derivFrom n p) = C (n:ℝ) * spec ρ p + X * derivative (spec ρ p) := by
  induction p generalizing n with
  | nil => simp [derivFrom]
  | cons a p ih =>
    rw [derivFrom,spec_cons,ih,spec_cons,derivative_add,derivative_C,derivative_mul,
      derivative_X,Expr.eval_mul]
    simp
    ring

theorem spec_deriv (ρ : α → ℝ) (p : UP α) :
    spec ρ (deriv p) = derivative (spec ρ p) := by
  cases p with
  | nil => simp [deriv,derivFrom]
  | cons a p => simp [deriv,spec_derivFrom,derivative_mul]

theorem coeff_spec (ρ : α → ℝ) (p : UP α) (n : ℕ) :
    (spec ρ p).coeff n = (p[n]?.getD 0).eval ρ := by
  induction p generalizing n with
  | nil => simp
  | cons a p ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [spec_cons,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,ih]
      rfl

theorem natDegree_spec_le (ρ : α → ℝ) (p : UP α) :
    (spec ρ p).natDegree ≤ p.length - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_spec,List.getElem?_eq_none (by omega : p.length ≤ n)]
  simp

theorem coeff_spec_lead (ρ : α → ℝ) (p : UP α) :
    (spec ρ p).coeff (p.length-1) = (lead p).eval ρ := by
  rw [lead,List.getLast?_eq_getElem?,coeff_spec]

theorem natDegree_spec (ρ : α → ℝ) (p : UP α) (h : (lead p).eval ρ ≠ 0) :
    (spec ρ p).natDegree = p.length - 1 :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_spec_le ρ p) (by
    rw [coeff_spec_lead]; exact h)

theorem leadingCoeff_spec (ρ : α → ℝ) (p : UP α) (h : (lead p).eval ρ ≠ 0) :
    (spec ρ p).leadingCoeff = (lead p).eval ρ := by
  rw [Polynomial.leadingCoeff,natDegree_spec ρ p h,coeff_spec_lead]

theorem spec_ne_zero (ρ : α → ℝ) (p : UP α) (h : (lead p).eval ρ ≠ 0) :
    spec ρ p ≠ 0 := by
  intro e
  have hh := coeff_spec_lead ρ p
  rw [e,coeff_zero] at hh
  exact h hh.symm

theorem length_pos (ρ : α → ℝ) (p : UP α) (h : (lead p).eval ρ ≠ 0) :
    0 < p.length := by
  cases p with
  | nil => simp [lead] at h
  | cons a p => simp

theorem spec_snoc (ρ : α → ℝ) (p : UP α) (a : Expr α) :
    spec ρ (p ++ [a]) = spec ρ p + X ^ p.length * C (a.eval ρ) := by
  induction p with
  | nil => simp
  | cons b p ih =>
    rw [List.cons_append,spec_cons,ih,spec_cons,List.length_cons,pow_succ]
    ring

theorem spec_split (ρ : α → ℝ) (p : UP α) :
    spec ρ p = spec ρ p.dropLast + X ^ (p.length-1) * C ((lead p).eval ρ) := by
  by_cases hp : p = []
  · simp [hp,lead]
  have h : p.dropLast ++ [lead p] = p := by
    apply List.dropLast_append_getLast?
    simp [lead,List.getLast?_eq_some_getLast hp]
  simpa only [h,List.length_dropLast] using spec_snoc ρ p.dropLast (lead p)

theorem spec_dropLast (ρ : α → ℝ) (p : UP α) (h : (lead p).eval ρ = 0) :
    spec ρ p.dropLast = spec ρ p := by
  simpa only [h,map_zero,mul_zero,add_zero] using (spec_split ρ p).symm

assert_kernel_only deriv_length
assert_kernel_only spec_deriv
assert_kernel_only coeff_spec
assert_kernel_only natDegree_spec_le
assert_kernel_only natDegree_spec
assert_kernel_only leadingCoeff_spec
assert_kernel_only spec_ne_zero
assert_kernel_only length_pos
assert_kernel_only spec_split
assert_kernel_only spec_dropLast

end UP
end TetraStereo.Combinatorics.Universal
