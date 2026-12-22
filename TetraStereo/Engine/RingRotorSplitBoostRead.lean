import TetraStereo.Engine.RingRotorSplitBoostOffset

/-! # Measurability of the two pieces of a delayed molecular path -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ}

def history (B : ℝ → Ω → ℝ) (ω : Ω) (s : ℝ) := B (max s 0) ω

theorem path_from_history (H : Wiener.Process μ ℱ B) (ht : 0 ≤ t) (y : Initial) :
    Measurable[MeasurableSpace.comap (history B) inferInstance] (delayedPath B t y) := by
  have hc := H.continuous
  have hz := H.start
  letI : MeasurableSpace Ω := MeasurableSpace.comap (history B) inferInstance
  have hm (s : ℝ) (hs : 0 ≤ s) : Measurable (B s) := by
    have h := (measurable_pi_apply s).comp (comap_measurable (history B))
    simpa only [Function.comp_def,history,max_eq_left hs] using h
  apply measurable_pi_lambda
  intro r
  have h := add_nonneg ht (le_max_right r 0)
  have hM := memory_meas (fun ω s => B s ω) hc hz hm h
  exact (measurable_const.add hM).prodMk ((measurable_const.add (hm _ h)).sub hM)

def delay (t : ℝ) (Z : Orbit I J) (r : ℝ) := Z (t + max r 0)

omit [Fintype I] [Nonempty I] [Fintype J] in
@[fun_prop] theorem delay_meas (s : ℝ) : Measurable (delay (I := I) (J := J) s) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def join (Z : Path × Orbit I J) := C.add Z.2 Z.1

omit [Nonempty I] in
@[fun_prop] theorem join_meas : Measurable C.join := by
  unfold join add shift
  fun_prop

assert_kernel_only path_from_history
assert_kernel_only join_meas

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
