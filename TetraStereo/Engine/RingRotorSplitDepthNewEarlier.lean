import TetraStereo.Engine.RingRotorSplitDepthNewBrownian

/-! # Transfer of the earlier retrospective mean from two marginal weak limits -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

open Wiener
variable [IsProbabilityMeasure μ] {β : ℝ} {B D : ℝ → Ω → ℝ} {ℋ ℋ' : Filtration ℝ m}

def soonest (X : ℕ → Ω → ℝ) (a β L : ℝ) (ω : Ω) :=
  min (hindsight X a β L ω) (hindsight (-X) a β L ω)

theorem Online.earlier_transfer (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1)
    (P : Process μ ℋ B) (Q : Process μ ℋ' D)
    (hw : TendstoInDistribution (normalizedPair X a β v) atTop
      (fun ω => (unitMaximumTime B ω,time B 1 ω)) μ)
    (hw' : TendstoInDistribution (normalizedPair (-X) a β v) atTop
      (fun ω => (unitMaximumTime D ω,time D 1 ω)) μ) :
    Tendsto (mean μ v (soonest X a β)) atTop (𝓝 (1/6)) := by
  have hz := ((H.retro_transfer ha ha' hb hb' P hw).add
    (H.reversed.retro_transfer ha ha' hb hb' Q hw')).sub (H.later_mean ha ha' hb hb')
  rw [show (1:ℝ)/3+1/3-1/2 = 1/6 by norm_num] at hz
  apply hz.congr'
  filter_upwards [H.retro_int ha ha' hb hb',H.reversed.retro_int ha ha' hb hb',
    H.later_int ha ha' hb hb'] with L hi hj hk
  let A := fun ω => (hindsight X a β L ω : ℝ)
  let B' := fun ω => (hindsight (-X) a β L ω : ℝ)
  have he (ω : Ω) : (soonest X a β L ω : ℝ) = A ω + B' ω - (later X a β L ω : ℝ) := by
    unfold A B' soonest later
    rcases le_total (hindsight X a β L ω) (hindsight (-X) a β L ω) with h | h
    · rw [min_eq_left h,max_eq_right h]; ring
    · rw [min_eq_right h,max_eq_left h]; ring
  have hu : Integrable (fun ω => A ω + B' ω) μ := hi.add hj
  have hi' : Integrable A μ := hi
  have hj' : Integrable B' μ := hj
  simp only [mean,he]
  rw [integral_sub hu hk,integral_add hi' hj']
  unfold A B'
  ring

assert_kernel_only Online.earlier_transfer
end TetraStereo.Engine.RingSaddle.Depth
