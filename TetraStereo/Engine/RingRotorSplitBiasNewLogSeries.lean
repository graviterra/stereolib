import TetraStereo.Engine.RingRotorSplitBiasNewTurnScore

/-! # Twice differentiating the full turn product -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

variable {ω : BrownianPath}

def curveSlope (ω : BrownianPath) (x : ℝ) :=
  ∑' r : switches ω, turnScore r x

theorem switch_log_sum (hs : Summable (fun r : switches ω => (r:ℝ)^2)) (hx : 0 < x) :
    HasSum (fun r : switches ω => log (rangeFactor x r)) (log (switchLap ω x)) := by
  have ht := switch_product hs hx
  unfold HasProd at ht
  refine (ht.log (switchLap_pos ω x).ne').congr ?_
  intro s
  exact Real.log_prod fun r _ => by
    have hr := r.property.1
    rw [rangeFactor_of_pos hx hr]
    exact (div_pos (mul_pos hx hr) (sinh_pos_iff.mpr (mul_pos hx hr))).ne'

theorem switch_log_deriv (hs : Summable (fun r : switches ω => (r:ℝ)^2)) (hx : 0 < x) :
    HasDerivAt (fun y => log (switchLap ω y)) (curveSlope ω x) x := by
  have ht : x ∈ Ioo 0 (x+1) := ⟨hx,by linarith⟩
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun r : switches ω => fun y => log (rangeFactor y r))
    (g' := fun r : switches ω => turnScore r)
    (hs.mul_left (x+1)) isOpen_Ioo isPreconnected_Ioo
    (fun r y hy => turnFactor_derivative hy.1 r.property.1)
    (fun r y hy => (turnScore_norm hy.1 r.property.1).trans
      (mul_le_mul_of_nonneg_right hy.2.le (sq_nonneg _)))
    ht (switch_log_sum hs hx).summable ht
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (switch_log_sum hs hy).tsum_eq.symm

theorem switch_slope_deriv (hs : Summable (fun r : switches ω => (r:ℝ)^2)) (hx : 0 < x) :
    HasDerivAt (curveSlope ω) (-curveCost x ω / x^2) x := by
  have ht : x ∈ Ioi 0 := hx
  have hu : Summable (fun r : switches ω => turnScore r x) :=
    Summable.of_norm_bounded (hs.mul_left x) (fun r => turnScore_norm hx r.property.1)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun r : switches ω => turnScore r)
    (g' := fun r : switches ω => fun y => -turnLoss y r / y^2)
    hs isOpen_Ioi isPreconnected_Ioi
    (fun r _ hy => turnScore_derivative hy r.property.1)
    (fun r _ hy => turnLoss_norm hy r.property.1)
    ht hu ht
  rw [tsum_div_const,tsum_neg] at h
  exact h

assert_kernel_only switch_log_deriv
assert_kernel_only switch_slope_deriv
end TetraStereo.Engine.RingSaddle.Wiener
