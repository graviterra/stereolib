import TetraStereo.Engine.RingRotorSplitMatrixNoisyCoupled

/-! # The two triangular changes of variables are mutual Borel inverses -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Coupled
variable {ι : Type} (M : Coupled ι)

variable {A : Type} [MeasurableSpace A]

@[fun_prop] theorem advance_meas {n : ℕ} {c p : A → ι → ℝ} (hc : Measurable c)
    (hp : Measurable p) : Measurable (fun t => M.advance n (c t) (p t)) := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_const.mul ((measurable_pi_apply i).comp hc)).add
    ((measurable_pi_apply i).comp ((M.gmeas n).comp hp))).add
      ((measurable_pi_apply i).comp ((M.fmeas (n+1)).comp hp))

@[fun_prop] theorem next_meas {n : ℕ} {r : ℝ} {q c y : A → ι → ℝ}
    (hq : Measurable q) (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun t => M.next n r (q t) (c t) (y t)) := by
  unfold next
  fun_prop

@[fun_prop] theorem free_meas {n : ℕ} {r : ℝ} {q c p : A → ι → ℝ}
    (hq : Measurable q) (hc : Measurable c) (hp : Measurable p) :
    Measurable (fun t => M.free n r (q t) (c t) (p t)) := by
  unfold free
  fun_prop

theorem restore_meas (xs : Schedule) (n : ℕ) {q c : A → ι → ℝ} {y : A → ι → Record}
    (hq : Measurable q) (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun t => M.restore xs n (q t) (c t) (y t)) := by
  induction xs generalizing n q c y with
  | nil => exact hy
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    simp only [restore]
    apply prepend_meas
    · fun_prop
    · apply ih <;> fun_prop

theorem adjust_meas (xs : Schedule) (n : ℕ) {q c : A → ι → ℝ} {y : A → ι → Record}
    (hq : Measurable q) (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun t => M.adjust xs n (q t) (c t) (y t)) := by
  induction xs generalizing n q c y with
  | nil => exact hy
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    simp only [adjust]
    apply prepend_meas
    · fun_prop
    · apply ih <;> fun_prop

theorem free_next (n : ℕ) (r : ℝ) (q c y : ι → ℝ) :
    M.free n r q c (M.next n r q c y) = y := by
  funext i
  unfold free next
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (M.bpos n).ne',
    add_sub_cancel_right, mul_div_cancel_left₀ _ M.σpos.ne']

theorem next_free (n : ℕ) (r : ℝ) (q c p : ι → ℝ) :
    M.next n r q c (M.free n r q c p) = p := by
  funext i
  unfold next free
  rw [mul_div_cancel₀ _ M.σpos.ne', sub_add_cancel, mul_div_cancel₀ _ (M.bpos n).ne',
    add_sub_cancel]

theorem adjust_restore (xs : Schedule) (n : ℕ) (q c : ι → ℝ) (y : ι → Record) :
    M.adjust xs n q c (M.restore xs n q c y) = y := by
  induction xs generalizing n q c y with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    simp only [restore,adjust,head_prepend,tail_prepend,free_next,ih,prepend_head]

theorem restore_adjust (xs : Schedule) (n : ℕ) (q c : ι → ℝ) (y : ι → Record) :
    M.restore xs n q c (M.adjust xs n q c y) = y := by
  induction xs generalizing n q c y with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    simp only [restore,adjust,head_prepend,tail_prepend,next_free,ih,prepend_head]

def transform (xs : Schedule) (n : ℕ) (q c : ι → ℝ) : (ι → Record) ≃ᵐ (ι → Record) where
  toFun := M.restore xs n q c
  invFun := M.adjust xs n q c
  left_inv := M.adjust_restore xs n q c
  right_inv := M.restore_adjust xs n q c
  measurable_toFun := M.restore_meas xs n measurable_const measurable_const measurable_id
  measurable_invFun := M.adjust_meas xs n measurable_const measurable_const measurable_id

assert_kernel_only adjust_restore
assert_kernel_only restore_adjust
assert_kernel_only transform
end Coupled

end TetraStereo.Engine.RingSaddle.Launch.Parallel
