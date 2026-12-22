import TetraStereo.Engine.RingRotorSplitExitGain

/-!
# Finite- and infinite-horizon gain is supported on the unit interval

Multiply each candidate cost by the displacement variance for the
second inequality. The two minima need not use the same optimizer.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitExit
open Bridge

theorem info_gain (a : ℝ) {e f : ℝ} (hf : 0 < f) (hfe : f ≤ e) (l : List ℝ) :
    info a e l ≤ info a f l ∧ f * info a f l ≤ e * info a e l := by
  have he := hf.trans_le hfe
  induction l with
  | nil => simp [info]
  | cons r l ih =>
    rw [info,info]
    have h₁ := step_minimum a r 1 he (info_nonneg a he.le l)
    have h₂ := step_minimum a r 1 hf (info_nonneg a hf.le l)
    constructor
    · obtain ⟨z,hz⟩ := h₂.1
      have hl := h₁.2 (mem_range_self z)
      simp only [one_pow,mul_one,cost] at hz hl
      rw [← hz]
      exact hl.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hf hfe))
          (mul_le_mul_of_nonneg_right ih.1 (sq_nonneg z)))
    · obtain ⟨z,hz⟩ := h₁.1
      have hl := h₂.2 (mem_range_self z)
      simp only [one_pow,mul_one,cost] at hz hl
      rw [← hz]
      refine (mul_le_mul_of_nonneg_left hl hf.le).trans ?_
      rw [mul_add,mul_add,mul_div_cancel₀ _ hf.ne',mul_add e,mul_add e,mul_div_cancel₀ _ he.ne',
        ← mul_assoc f _ (z^2),← mul_assoc e _ (z^2)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hfe (sq_nonneg _)) le_rfl)
        (mul_le_mul_of_nonneg_right ih.2 (sq_nonneg z))

theorem record_gain (a : ℝ) {L D : ℝ} (hd : L ≤ D) (x : ℕ → ℝ) (N : Option ℕ) :
    record a L x N ≤ record a D x N ∧
    record a D x N ≤ exp (2*(D-L)) * record a L x N := by
  have h (m : ℕ) : finiteJ a L x m ≤ finiteJ a D x m ∧
      finiteJ a D x m ≤ exp (2*(D-L)) * finiteJ a L x m := by
    have hi := info_gain a (exp_pos (-(2*D))) (exp_le_exp.mpr (by linarith : -(2*D) ≤ -(2*L)))
      ((word x m).map exp)
    refine ⟨hi.1, (mul_le_mul_iff_right₀ (exp_pos (-(2*D)))).mp ?_⟩
    rw [← mul_assoc,← exp_add,show -(2*D)+2*(D-L) = -(2*L) by ring]
    exact hi.2
  cases N with
  | some m => exact h m
  | none =>
    rw [record,record]
    exact ⟨ciSup_le (fun m => (h m).1.trans (le_ciSup (finite_bounded _ _ _) m)),
      ciSup_le (fun m => (h m).2.trans (mul_le_mul_of_nonneg_left
        (le_ciSup (finite_bounded _ _ _) m) (exp_pos _).le))⟩

def gain (a c L : ℝ) (x : ℕ → ℝ) (N : Option ℕ) :=
  (log (record a (c*L) x N) - log (record a L x N)) / (2*(c-1)*L)

theorem gain_support {a c L : ℝ} (ha : 0 ≤ a) (hc : 1 < c) (hL : 0 < L)
    (x : ℕ → ℝ) (N : Option ℕ) : gain a c L x N ∈ Icc (0:ℝ) 1 := by
  by_cases hb : beyond 0 N
  · have hl := record_pos ha L x hb
    have hd := record_pos ha (c*L) x hb
    have h := record_gain a (show L ≤ c*L by nlinarith) x N
    have hr := log_le_log hd h.2
    rw [log_mul (exp_pos _).ne' hl.ne',log_exp] at hr
    have hp : 0 < 2*(c-1)*L := by
      have : 0 < c-1 := by linarith
      positivity
    exact ⟨div_nonneg (sub_nonneg.mpr (log_le_log hl h.1)) hp.le,
      (div_le_one hp).mpr (by linarith)⟩
  · have h : N = some 0 := by cases N <;> simp_all [beyond]
    simp [h,gain,record,finiteJ,word,info]

theorem gain_identity {c L : ℝ} (hc : 1 < c) (hL : 0 < L) (a : ℝ)
    (x : ℕ → ℝ) (N : Option ℕ) :
    (c*exponent a (c*L) x N - exponent a L x N)/(c-1) = gain a c L x N := by
  have hp := zero_lt_one.trans hc
  have hd : 0 < c-1 := by linarith
  unfold gain exponent
  field_simp

assert_kernel_only gain_support
assert_kernel_only gain_identity
end TetraStereo.Engine.RingSaddle.SplitExit
