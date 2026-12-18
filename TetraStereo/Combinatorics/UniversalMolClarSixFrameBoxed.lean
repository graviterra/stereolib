import TetraStereo.Combinatorics.UniversalMolClarSixFrameSection

/-! # Compact real coefficient boxes and continuous evaluations
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {m : ℕ} {P : ℂ[X]}

abbrev Boxed (m : ℕ) := Fin (m+1) → Set.Icc (-1 : ℝ) 1

def body (u : Boxed m) : ℂ[X] := ∑ i, C ((u i).val : ℂ) * X ^ i.val

theorem body_degree (u : Boxed m) : (body u).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

theorem body_eval (u : Boxed m) (z : ℂ) :
    (body u).eval z = ∑ i, ((u i).val : ℂ) * z ^ i.val := by
  simp [body,eval_finset_sum]

theorem body_real (u : Boxed m) : Reflect (body u) := by
  intro z
  simp [body_eval]

theorem body_coeff (u : Boxed m) (i : Fin (m+1)) :
    (body u).coeff i.val = ((u i).val : ℂ) := by
  rw [body,finset_sum_coeff,sum_eq_single i]
  · simp [coeff_C_mul,coeff_X_pow]
  · intro j _ h
    simp [coeff_C_mul,coeff_X_pow,show i.val ≠ j.val from fun e => h (Fin.ext e.symm)]
  simp

theorem represent (p : P.natDegree ≤ m) (r : Reflect P)
    (u : ∀ i ≤ m, ‖P.coeff i‖ ≤ 1) : ∃ v : Boxed m, body v = P := by
  let v : Boxed m := fun i => ⟨(P.coeff i.val).re,abs_le.mp
    ((Complex.abs_re_le_norm _).trans (u _ (Nat.le_of_lt_succ i.isLt)))⟩
  refine ⟨v,?_⟩
  ext i
  by_cases h : i ≤ m
  · exact (body_coeff v ⟨i,Nat.lt_succ_of_le h⟩).trans
      (Complex.conj_eq_iff_re.mp (reflected_coeff r i))
  rw [coeff_eq_zero_of_natDegree_lt ((body_degree v).trans_lt (not_le.mp h)),
    coeff_eq_zero_of_natDegree_lt (p.trans_lt (not_le.mp h))]

variable {X : Type*} [TopologicalSpace X]

theorem eval_cont {u : X → Boxed m} {z : X → ℂ} (a : Continuous u)
    (b : Continuous z) : Continuous (fun x => (body (u x)).eval (z x)) := by
  simp only [body_eval]
  exact continuous_finset_sum _ fun i _ =>
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      ((continuous_apply i).comp a))).mul (b.pow _)

assert_kernel_only represent
assert_kernel_only eval_cont
end
end TetraStereo.Clar.Six.Frame
