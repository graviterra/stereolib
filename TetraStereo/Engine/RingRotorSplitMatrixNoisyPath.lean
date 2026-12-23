import TetraStereo.Engine.RingRotorSplitMatrixNoisyBorel

/-! # Infinite physical paths with simultaneous vector kicks -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Coupled
variable {ι : Type} (M : Coupled ι)

variable (s : ℕ → ℝ × ℝ)

def path (n : ℕ) (q v : ι → ℝ) (ω : ι → Bath) (i : ι) (k : ℕ) :=
  M.trajectory (segment s n (k+1)) n q v ω i k

theorem physical_all (n : ℕ) (q v d c : ι → ℝ) (ω : ι → Bath)
    (hv : ∀ i, v i + M.f n q i = M.σ * d i + c i) :
    M.path s n q v ω = M.restoreAll s n q c (fun i => freePath M.a s n (d i) (ω i)) := by
  funext i k
  unfold path restoreAll
  rw [M.physical _ n q v d c ω hv]
  clear hv v
  induction k generalizing n q d c ω with
  | zero => rfl
  | succ k ih =>
    exact ih (n+1)
      (M.next n (s n).1 q c (fun j =>
        ((s n).1+M.a) * d j + (ω j 0).1 + Real.sqrt (s n).2 * (ω j 0).2))
      (fun j => M.a*d j+(ω j 0).1) (M.advance n c (M.next n (s n).1 q c (fun j =>
        ((s n).1+M.a) * d j + (ω j 0).1 + Real.sqrt (s n).2 * (ω j 0).2))) (tail ω)

theorem path_eq (q d : ι → ℝ) :
    M.path s 0 q (fun i => M.σ * d i) =
      (M.transformAll s 0 q (M.f 0 q)) ∘
        (fun ω : ι → Bath => fun i => freePath M.a s 0 (d i) (ω i)) :=
  funext fun ω => M.physical_all s _ _ _ d _ ω fun _ => rfl

@[fun_prop] theorem path_meas (q d : ι → ℝ) :
    Measurable (M.path s 0 q (fun i => M.σ * d i)) := by
  rw [M.path_eq s q d]
  exact (M.transformAll ..).measurable.comp (measurable_pi_lambda _ fun i =>
    (Parallel.free_meas ..).comp (measurable_pi_apply i))

variable [Fintype ι]

def full (q d : ι → ℝ) :=
  (Measure.pi fun _ : ι => stream).map (M.path s 0 q (fun i => M.σ * d i))

instance full_prob (q d : ι → ℝ) : IsProbabilityMeasure (M.full s q d) :=
  Measure.isProbabilityMeasure_map (M.path_meas s q d).aemeasurable

theorem full_law (q d : ι → ℝ) :
    M.full s q d = (Measure.pi fun i => freeStream M.a s (d i)).map
      (M.transformAll s 0 q (M.f 0 q)) := by
  have hr : (Measure.pi fun _ : ι => stream).map
      (fun ω : ι → Bath => fun i => freePath M.a s 0 (d i) (ω i)) =
      Measure.pi fun i => freeStream M.a s (d i) :=
    Measure.pi_map_pi (μ := fun _ : ι => stream)
      (f := fun i => freePath M.a s 0 (d i)) (fun _ => by fun_prop)
  rw [full, M.path_eq s q d, ← hr, Measure.map_map (M.transformAll ..).measurable (by fun_prop)]

theorem adjusted_full (q d : ι → ℝ) :
    (M.full s q d).map (M.transformAll s 0 q (M.f 0 q)).symm =
      Measure.pi fun i => freeStream M.a s (d i) := by
  rw [M.full_law, Measure.map_map (M.transformAll ..).symm.measurable
      (M.transformAll ..).measurable]
  have he : (M.transformAll s 0 q (M.f 0 q)).symm ∘ M.transformAll s 0 q (M.f 0 q) = id :=
    funext (M.adjust_restore_all s 0 q (M.f 0 q))
  rw [he,Measure.map_id]

assert_kernel_only physical_all
assert_kernel_only path_meas
assert_kernel_only full_law
assert_kernel_only adjusted_full
end Coupled

end TetraStereo.Engine.RingSaddle.Launch.Parallel
