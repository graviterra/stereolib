import TetraStereo.Engine.RingRotorSplitMatrixNoisyExperiment
import TetraStereo.Engine.RingRotorSplitOneStep

/-! # Prefix laws of the free displacement sequence -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

open Bridge

def freePath (a : ℝ) (s : ℕ → ℝ × ℝ) (n : ℕ) (d : ℝ) (ω : Bath) (k : ℕ) :=
  read a (segment s n (k+1)) d ω k

theorem free_cons (a : ℝ) (s : ℕ → ℝ × ℝ) (n : ℕ) (d : ℝ) (ω : Bath) :
    freePath a s n d ω = push (((s n).1+a)*d+(ω 0).1+Real.sqrt (s n).2*(ω 0).2)
      (freePath a s (n+1) (a*d+(ω 0).1) (rest ω)) := by
  funext k
  cases k <;> rfl

@[fun_prop] theorem free_meas (a : ℝ) (s : ℕ → ℝ × ℝ) (n : ℕ) (d : ℝ) :
    Measurable (freePath a s n d) := measurable_pi_lambda _ fun k =>
  (measurable_pi_apply k).comp (read_meas ..)

theorem cut_free (a : ℝ) (s : ℕ → ℝ × ℝ) (n : ℕ) (d : ℝ) (ω : Bath) (k : ℕ) :
    cut k (freePath a s n d ω) = read a (segment s n k) d (truncate k ω) := by
  induction k generalizing n d ω with
  | zero => funext i; simp [cut,segment,read]
  | succ k ih =>
    have hc (p : ℝ) (y : Record) : cut (k+1) (push p y) = push p (cut k y) := by
      funext i
      cases i <;> simp [cut,push]
    rw [free_cons,hc,ih]
    rfl

def freeStream (a : ℝ) (s : ℕ → ℝ × ℝ) (d : ℝ) := stream.map (freePath a s 0 d)

instance free_prob (a : ℝ) (s : ℕ → ℝ × ℝ) (d : ℝ) :
    IsProbabilityMeasure (freeStream a s d) :=
  Measure.isProbabilityMeasure_map (free_meas ..).aemeasurable

theorem free_marginal (a : ℝ) (s : ℕ → ℝ × ℝ) (d : ℝ) (k : ℕ) :
    (freeStream a s d).map (cut k) = law a (segment s 0 k) d := by
  have hlen : ∀ n, (segment s n k).length = k := by
    induction k with
    | zero => intro n; rfl
    | succ k ih => intro n; simp [segment, ih]
  rw [freeStream, Measure.map_map (cut_meas _) (free_meas ..), law, hlen,
    ← truncate_stream, Measure.map_map (read_meas ..) (truncate_meas _)]
  exact congrArg (fun f => stream.map f) (funext fun ω => cut_free a s 0 d ω k)

theorem free_prefixes (a : ℝ) {s : ℕ → ℝ × ℝ} (hs : ∀ i, 0 ≤ (s i).2) :
    prefixes (freeStream a s) (fun n => score a (segment s 0 n))
      (fun n => precision a (segment s 0 n)) := by
  intro n
  simp only [free_marginal]
  exact experiment (segment_valid hs 0 n) _

assert_kernel_only cut_free
assert_kernel_only free_marginal
assert_kernel_only free_prefixes

end TetraStereo.Engine.RingSaddle.Launch.Parallel
