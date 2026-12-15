import TetraStereo.Combinatorics.UniversalPolyDegree

/-!
# Sign-preserving pseudo-remainder

A cancellation lowers the written length even if the numerator's
leading coefficient specializes to zero. Its multiplier is the square
of the divisor's leading coefficient, so the sign at any real root
of the divisor is preserved in either sign branch.
-/

namespace TetraStereo.Combinatorics.Universal

open Polynomial

namespace UP

variable {α : Type}

theorem plus_length (p q : UP α) : (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus]
    | cons b q => simp [plus,ih]

theorem scale_length (a : Expr α) (p : UP α) : (scale a p).length = p.length := by
  simp [scale]

theorem minus_length (p q : UP α) : (minus p q).length = max p.length q.length := by
  rw [minus,plus_length,scale_length]

theorem shift_length (k : ℕ) (p : UP α) : (shift k p).length = k + p.length := by
  simp [shift]

theorem cancel_length (n d : UP α) (hd : 0 < d.length) (h : d.length ≤ n.length) :
    (cancel n d).length = n.length - 1 := by
  rw [cancel, minus_length, scale_length, shift_length, scale_length,
    List.length_dropLast,List.length_dropLast]
  omega

theorem spec_cancel (ρ : α → ℝ) (n d : UP α) (hd : 0 < d.length) (h : d.length ≤ n.length) :
    spec ρ (cancel n d) =
      C (((lead d).eval ρ)^2) * spec ρ n -
      X ^ (n.length-d.length) * C ((lead d).eval ρ * (lead n).eval ρ) * spec ρ d := by
  rw [cancel,spec_minus,spec_scale,spec_shift,spec_scale,Expr.eval_mul,Expr.eval_mul,
    spec_split ρ n,spec_split ρ d,show n.length-1 = n.length-d.length+(d.length-1) by omega,
    pow_add,map_mul,map_mul,map_pow]
  ring

theorem remAux_length (k : ℕ) (n d : UP α) (hd : 0 < d.length) (fuel : n.length ≤ k) :
    (remAux k n d).length < d.length := by
  induction k generalizing n with
  | zero =>
    rw [remAux]
    omega
  | succ k ih =>
    rw [remAux]
    split
    · assumption
    next h =>
      apply ih
      rw [cancel_length n d hd (le_of_not_gt h)]
      omega

theorem rem_length (n d : UP α) (hd : 0 < d.length) : (rem n d).length < d.length :=
  remAux_length _ n d hd le_rfl

theorem spec_remAux (ρ : α → ℝ) (k : ℕ) (n d : UP α) (hd : (lead d).eval ρ ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ∃ q : Polynomial ℝ,
      spec ρ (remAux k n d) = C s * spec ρ n + q * spec ρ d := by
  induction k generalizing n with
  | zero => exact ⟨1,one_pos,0,by simp [remAux]⟩
  | succ k ih =>
    rw [remAux]
    split
    · exact ⟨1,one_pos,0,by simp⟩
    next h =>
      obtain ⟨s,hs,q,hq⟩ := ih (cancel n d)
      refine ⟨s * ((lead d).eval ρ)^2,mul_pos hs (sq_pos_of_ne_zero hd),
        q - C s * X ^ (n.length-d.length) * C ((lead d).eval ρ * (lead n).eval ρ),?_⟩
      rw [hq,spec_cancel ρ n d (length_pos ρ d hd) (le_of_not_gt h),map_mul C s]
      ring

theorem spec_rem (ρ : α → ℝ) (n d : UP α) (hd : (lead d).eval ρ ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ∃ q : Polynomial ℝ,
      spec ρ (rem n d) = C s * spec ρ n + q * spec ρ d :=
  spec_remAux ρ _ n d hd

assert_kernel_only cancel_length
assert_kernel_only spec_cancel
assert_kernel_only rem_length
assert_kernel_only spec_rem

end UP
end TetraStereo.Combinatorics.Universal
