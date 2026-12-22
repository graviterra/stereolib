import TetraStereo.Engine.RingRotorSplitMatrixUpper
import TetraStereo.Engine.RingRotorSplitMatrixActual
import Mathlib.Probability.Independence.InfinitePi

/-! # Mutual absolute continuity for actual observations under finite cost -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


open Affinity Power
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ → ℝ}
    (hx : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hm : ∀ n, μ.map (X n) = P.noise (s n))
include hx hi hm

omit hx hi hm in
def rows (s a : ℕ → ℝ) (n : ℕ) := (P.noise (s n)).map (fun x => a n+x)

theorem stream (a : ℕ → ℝ) :
    μ.map (fun ω n => X n ω + a n) = Measure.infinitePi (P.rows s a) := by
  have h := hi.comp (fun n (z : ℝ) => a n + z) (fun _ => by fun_prop)
  have he := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => measurable_const.add (hx n))).mp h
  have he' (n) : μ.map (fun ω => a n+X n ω) = P.rows s a n := by
    rw [rows,← hm,Measure.map_map (by fun_prop) (hx n)]
    rfl
  simp only [he'] at he
  simpa only [add_comm] using he

theorem equivalent (hs : ∀ n, 0 ≤ s n) (a b : ℕ → ℝ)
    (h : Summable (fun n => cost P.κ (s n) (a n-b n))) :
    let A := μ.map (fun ω n => X n ω + a n)
    let B := μ.map (fun ω n => X n ω + b n)
    A ≪ B ∧ B ≪ A := by
  haveI := P.normalized (hx 0) (hm 0)
  haveI (z : ℝ) : IsProbabilityMeasure (P.noise z) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  haveI (r : ℕ → ℝ) (n : ℕ) : IsProbabilityMeasure (P.rows s r n) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hd (r : ℕ → ℝ) (n : ℕ) : Density volume (P.rows s r n) (fun x => P.pdf (s n) (x-r n)) :=
    P.density _ _
  dsimp only
  rw [P.stream hx hi hm a,P.stream hx hi hm b]
  apply (dichotomy (hd a) (hd b)).1
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => P.pair_upper _ _ _ (hs n))
    (h.mul_left P.upperConstant)
  rw [← (hd a n).affinity (hd b n)]
  exact sub_nonneg.mpr (((hd a n).tilt (hd b n)).bounds.2)

assert_kernel_only stream
assert_kernel_only equivalent
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
