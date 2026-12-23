import TetraStereo.Engine.RingRotorSplitBiasNewRFirst
import TetraStereo.Engine.RingRotorSplitBiasNewRMapping

/-! # Borel packaging of the actual continuous shapes and retained offsets -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
local instance posMeasRDisplay : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelRDisplay : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

/-- Each component is the entire score curve about the response root,
a retention indicator and a signed offset (zero when not retained). -/
abbrev Display (k : ℕ) := Fin k → C(ℝ,ℝ) × ℝ × ℝ

def translated (g : C(ℝ,ℝ)) (u : ℝ) : C(ℝ,ℝ) :=
  ⟨fun t => g (u+t),g.continuous.comp (continuous_const.add continuous_id)⟩

def modelPath (A B : ℝ) : C(ℝ,ℝ) :=
  ⟨fun t => leftWeight t*A+rightWeight t*B,by
    have hp : Continuous (fun t => √(Profile.rise t)) := by unfold Profile.rise; fun_prop
    have hd (t) : √(Profile.rise t) ≠ 0 := (sqrt_pos.mpr (Profile.rise_pos _)).ne'
    exact ((continuous_const.div hp hd).mul continuous_const).add
      ((Real.continuous_exp.div hp hd).mul continuous_const)⟩

def displayed (a : Fin (k+1) → ℝ) (x : ℝ) (R : Fin k → ℝ) (g : C(ℝ,ℝ)) : Display k :=
  fun i =>
    let l := leftProbes a x i
    let r := rightProbes a x i
    (translated g (R i), if g l * g r < 0 then (1,firstZero l r g - R i) else (0,0))

def limiting (z : Fin (k+1) → ℝ) : Display k :=
  fun i =>
    let A := z i.castSucc
    let B := z i.succ
    (modelPath A B, if A * B < 0 then (1,Real.log (|A / B|)) else (0,0))

theorem displayed_meas (a : Fin (k+1) → ℝ) (x : ℝ) (R : Fin k → ℝ) :
    Measurable (displayed a x R) := by
  refine measurable_pi_lambda _ fun i => Measurable.prodMk ?_ ?_
  · exact sample_embedding.measurable_comp_iff.mp
      (measurable_pi_lambda _ fun j => (continuous_eval_const (R i + denseSeq ℝ j)).measurable)
  let l := leftProbes a x i
  let r := rightProbes a x i
  have hm : MeasurableSet {g : C(ℝ,ℝ) | g l * g r < 0} := measurableSet_lt
    ((continuous_eval_const l).measurable.mul (continuous_eval_const r).measurable) measurable_const
  exact Measurable.ite hm (measurable_const.prodMk ((firstZero_meas l r).sub_const _)) measurable_const

theorem limiting_meas : Measurable (limiting (k := k)) := by
  refine measurable_pi_lambda _ fun i => Measurable.prodMk ?_ ?_
  · apply sample_embedding.measurable_comp_iff.mp
    refine measurable_pi_lambda _ fun j => ?_
    exact ((measurable_pi_apply i.castSucc).const_mul _).add
      ((measurable_pi_apply i.succ).const_mul _)
  have hm : MeasurableSet {g : Fin (k+1) → ℝ | g i.castSucc * g i.succ < 0} :=
    measurableSet_lt ((measurable_pi_apply i.castSucc).mul (measurable_pi_apply i.succ)) measurable_const
  exact Measurable.ite hm (measurable_const.prodMk
    ((measurable_pi_apply i.castSucc).div (measurable_pi_apply i.succ)).abs.log) measurable_const

assert_kernel_only displayed_meas
assert_kernel_only limiting_meas
end TetraStereo.Engine.RingSaddle.Vary.Anchor
