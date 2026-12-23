import TetraStereo.Engine.RingRotorSplitMatrixNoisyRecovery

/-! # Physical finite test experiments are exactly the infinite-record marginals -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {ι : Type}

def blockCut (k : ℕ) (y : ι → Record) (i : ι) := cut k (y i)

@[fun_prop] theorem blockCut_meas (k : ℕ) : Measurable (blockCut (ι := ι) k) :=
  measurable_pi_lambda _ fun i => (cut_meas k).comp (measurable_pi_apply i)

theorem cut_prepend (k : ℕ) (p : ι → ℝ) (y : ι → Record) :
    blockCut (k+1) (prepend p y) = prepend p (blockCut k y) := by
  funext i n
  cases n <;> simp [blockCut,cut,prepend,push]

namespace Coupled
variable (M : Coupled ι) (s : ℕ → ℝ × ℝ)

theorem cut_restore (n : ℕ) (q c : ι → ℝ) (y : ι → Record) (k : ℕ) :
    blockCut k (M.restoreAll s n q c y) =
      M.restore (segment s n k) n q c (blockCut k y) := by
  induction k generalizing n q c y with
  | zero => funext i j; simp [blockCut,cut,segment,restore]
  | succ k ih =>
    rw [M.restore_cons]
    simp only [cut_prepend,ih]
    have he : blockCut (k+1) y = prepend (head y) (blockCut k (tail y)) :=
      (congrArg (blockCut (k+1)) (prepend_head y).symm).trans (cut_prepend ..)
    rw [he]
    rfl

variable [Fintype ι]

theorem marginal (q d : ι → ℝ) (k : ℕ) :
    (M.full s q d).map (blockCut k) = M.positions (segment s 0 k) q d := by
  have h : (Measure.pi fun i => freeStream M.a s (d i)).map (blockCut k) =
      Measure.pi fun i => law M.a (segment s 0 k) (d i) := by
    simp_rw [← free_marginal]
    exact Measure.pi_map_pi (μ := fun i => freeStream M.a s (d i)) (f := fun _ => cut k)
      (fun _ => (cut_meas k).aemeasurable)
  rw [M.full_law, M.position_law, ← h,
    Measure.map_map (blockCut_meas k) (M.transformAll ..).measurable,
    Measure.map_map (M.transform ..).measurable (blockCut_meas k)]
  exact congrArg (fun f => (Measure.pi fun i => freeStream M.a s (d i)).map f)
    (funext fun y => M.cut_restore s 0 q (M.f 0 q) y k)

assert_kernel_only cut_restore
assert_kernel_only marginal
end Coupled

end TetraStereo.Engine.RingSaddle.Launch.Parallel
