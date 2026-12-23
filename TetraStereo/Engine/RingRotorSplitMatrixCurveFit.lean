import TetraStereo.Engine.RingRotorSplitMatrixCurveLevel

/-! # One Borel estimator recovers the continuous fit for all launches together -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral
open Launch (stream bath Bath Record normal)
open Launch.FiniteShift (standard)
open Inverse (Pair infoAt record info_pos record_pos segment segment_record)
open TetraStereo.Engine.RingSaddle.Profile (energy Admissible)
open TetraStereo.Engine.RingSaddle.Profile.Block (clock tail covers regular)

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {a : ℝ} (ha : 0 < a) (S : ℕ → ℝ) {N : Option ℕ} (hn : covers 1 N)

open TopologicalSpace

def readings (N : Option ℕ) (u : ℝ) (ω : Bath) (i : ℕ) :=
  observe ha S N (denseSeq ℝ i) u ω

theorem readings_meas (N : Option ℕ) (u : ℝ) : Measurable (readings ha S N u) :=
  measurable_pi_lambda _ fun _ => observe_meas ..

def sample (f : C(ℝ,ℝ)) (i : ℕ) := f (denseSeq ℝ i)
theorem sample_embedding : MeasurableEmbedding sample := by
  have hm : Measurable sample := measurable_pi_lambda _ fun i =>
    (continuous_eval_const (denseSeq ℝ i)).measurable
  apply hm.measurableEmbedding
  intro f g hfg
  apply DFunLike.coe_injective
  apply Continuous.ext_on (denseRange_denseSeq ℝ) f.continuous g.continuous
  rintro _ ⟨i,rfl⟩
  exact congrFun hfg i

theorem decoder :
    ∃ D : (ℕ → Record) → C(ℝ,ℝ), Measurable D ∧
      ∀ᵐ ω ∂source N, ∀ u, D (readings ha S N u ω) = fitPath ha S hn u ω := by
  obtain ⟨D,hm,hd⟩ := sample_embedding.exists_measurable_extend measurable_id
    (fun _ => inferInstance)
  let r := fun (y : ℕ → Record) i => estimate ha S N (denseSeq ℝ i) (y i)
  have hr : Measurable r := measurable_pi_lambda _ fun i =>
    (estimate_meas ha S N _).comp (measurable_pi_apply i)
  refine ⟨D ∘ r,hm.comp hr,?_⟩
  filter_upwards [ae_all_iff.mpr fun i => fit_level ha S hn (denseSeq ℝ i)] with ω hw
  intro u
  have hx : r (readings ha S N u ω) = sample (fitPath ha S hn u ω) := funext fun i => hw i u
  rw [Function.comp_apply,hx]
  exact congrFun hd _

def fitter := (decoder ha S hn).choose

theorem fitter_meas : Measurable (fitter ha S hn) := (decoder ha S hn).choose_spec.1

def result (u : ℝ) (ω : Bath) := fitter ha S hn (readings ha S N u ω)

theorem result_meas (u : ℝ) : Measurable (result ha S hn u) :=
  (fitter_meas ha S hn).comp (readings_meas ha S N u)

theorem result_eq :
    ∀ᵐ ω ∂source N, ∀ u t, factor ha S N t * (result ha S hn u ω t - u) =
      (actual ha S hn).Z t ω := by
  filter_upwards [(decoder ha S hn).choose_spec.2] with ω hw
  intro u t
  rw [result,fitter,hw u]
  change factor ha S N t * (u + (actual ha S hn).Z t ω / factor ha S N t - u) = _
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (factor_pos ha S hn t).ne']

assert_kernel_only decoder
assert_kernel_only result_eq
end TetraStereo.Engine.RingSaddle.Vary.Anchor
