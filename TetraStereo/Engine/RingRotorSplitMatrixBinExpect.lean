import TetraStereo.Engine.RingRotorSplitMatrixBinDisplay
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Clock-measurable expectations of the complete marked display -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral Profile.Block TopologicalSpace
open Launch (Bath)
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
local instance displayMatrixExpectMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance displayMatrixExpectBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {α : ℝ} (hα : 0 < α) {N : Option ℕ} (hn : covers 1 N)
    {X : Ω → ℕ → ℝ} (hX : ∀ i, Measurable (fun ω => X ω i))

include hX in
theorem path_expectation (F : Ω → C(ℝ,ℝ) → ℝ)
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun ω => ∫ w, F ω (actualPath hα (SplitExit.walk (X ω)) hn w) ∂source N := by
  let K : Kernel Ω C(ℝ,ℝ) :=
    ⟨_,conditional_path hα hn (cumulative_meas hX)⟩
  haveI : IsMarkovKernel K :=
    ⟨fun ω => Measure.isProbabilityMeasure_map
      (actualPath_meas hα (SplitExit.walk (X ω)) hn).aemeasurable⟩
  have h := (hF.stronglyMeasurable.integral_kernel_prod_right (κ := K) (f := F)).measurable
  convert h using 1
  funext ω
  have hm : Measurable (F ω) := hF.comp measurable_prodMk_left
  exact (integral_map (actualPath_meas hα (SplitExit.walk (X ω)) hn).aemeasurable
    hm.aestronglyMeasurable).symm

include hX in
theorem display_expectation {a : Ω → Fin (k+1) → ℝ} {x : Ω → ℝ} {R : Ω → Fin k → ℝ}
    (ha : Measurable a) (hx : Measurable x) (hR : Measurable R)
    (φ : Display k → ℝ) (hφ : Measurable φ) :
    Measurable fun ω => ∫ w, φ (displayed (a ω) (x ω) (R ω)
      (actualPath hα (SplitExit.walk (X ω)) hn w)) ∂source N := by
  exact path_expectation hα hn hX (fun ω g => φ (displayed (a ω) (x ω) (R ω) g))
    (hφ.comp (displayed_joint (ha.comp measurable_fst) (hx.comp measurable_fst)
      (hR.comp measurable_fst) measurable_snd))

assert_kernel_only path_expectation
assert_kernel_only display_expectation
end TetraStereo.Engine.RingSaddle.Vary.Anchor
