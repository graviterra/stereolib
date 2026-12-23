import TetraStereo.Engine.RingRotorSplitMatrixNoisyStream

/-! # The simultaneous Borel change on infinite records -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Coupled
variable {ι : Type} (M : Coupled ι)

variable (s : ℕ → ℝ × ℝ)

def restoreAll (n : ℕ) (q c : ι → ℝ) (y : ι → Record) (i : ι) (k : ℕ) :=
  M.restore (segment s n (k+1)) n q c y i k

def adjustAll (n : ℕ) (q c : ι → ℝ) (y : ι → Record) (i : ι) (k : ℕ) :=
  M.adjust (segment s n (k+1)) n q c y i k

theorem restore_cons (n : ℕ) (q c : ι → ℝ) (y : ι → Record) :
    M.restoreAll s n q c y =
      let p := M.next n (s n).1 q c (head y)
      prepend p (M.restoreAll s (n+1) p (M.advance n c p) (tail y)) := by
  funext i k
  cases k <;> rfl

theorem adjust_cons (n : ℕ) (q c : ι → ℝ) (y : ι → Record) :
    M.adjustAll s n q c y =
      prepend (M.free n (s n).1 q c (head y)) (M.adjustAll s (n+1) (head y)
        (M.advance n c (head y)) (tail y)) := by
  funext i k
  cases k <;> rfl

theorem adjust_restore_all (n : ℕ) (q c : ι → ℝ) (y : ι → Record) :
    M.adjustAll s n q c (M.restoreAll s n q c y) = y := by
  funext i k
  induction k generalizing n q c y with
  | zero => exact congrFun (M.free_next n (s n).1 q c (head y)) i
  | succ k ih =>
    rw [M.adjust_cons, M.restore_cons]
    simp only [head_prepend,tail_prepend,prepend,push,ih]
    rfl

theorem restore_adjust_all (n : ℕ) (q c : ι → ℝ) (y : ι → Record) :
    M.restoreAll s n q c (M.adjustAll s n q c y) = y := by
  funext i k
  induction k generalizing n q c y with
  | zero => exact congrFun (M.next_free n (s n).1 q c (head y)) i
  | succ k ih =>
    rw [M.restore_cons, M.adjust_cons]
    simp only [head_prepend,tail_prepend,next_free,prepend,push,ih]
    rfl

def transformAll (n : ℕ) (q c : ι → ℝ) : (ι → Record) ≃ᵐ (ι → Record) where
  toFun := M.restoreAll s n q c
  invFun := M.adjustAll s n q c
  left_inv := M.adjust_restore_all s n q c
  right_inv := M.restore_adjust_all s n q c
  measurable_toFun := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => by
    have h := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp
      (M.transform (segment s n (k+1)) n q c).measurable)
    exact h
  measurable_invFun := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => by
    have h := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp
      (M.transform (segment s n (k+1)) n q c).symm.measurable)
    exact h

assert_kernel_only adjust_restore_all
assert_kernel_only restore_adjust_all
assert_kernel_only transformAll
end Coupled

end TetraStereo.Engine.RingSaddle.Launch.Parallel
