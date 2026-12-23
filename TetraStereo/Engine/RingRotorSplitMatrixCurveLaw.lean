import TetraStereo.Engine.RingRotorSplitMatrixCurveFit

/-! # Identity of path laws for the normalized fitted errors and the score curve -/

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

def actualPath (ω : Bath) : C(ℝ,ℝ) :=
  ⟨fun t => (actual ha S hn).Z t ω, (actual ha S hn).Z_continuous ω⟩

def fittedError (u : ℝ) (ω : Bath) : C(ℝ,ℝ) :=
  ⟨fun t => factor ha S N t * (result ha S hn u ω t - u),
    (factor_cont ha S hn).mul ((result ha S hn u ω).continuous.sub continuous_const)⟩

theorem actualPath_meas : Measurable (actualPath ha S hn) :=
  sample_embedding.measurable_comp_iff.mp
    (measurable_pi_lambda _ fun i => (actual ha S hn).measurable_Z (denseSeq ℝ i))

theorem fittedError_meas (u : ℝ) : Measurable (fittedError ha S hn u) :=
  sample_embedding.measurable_comp_iff.mp (measurable_pi_lambda _ fun i =>
    measurable_const.mul (((continuous_eval_const (denseSeq ℝ i)).measurable.comp
      (result_meas ha S hn u)).sub_const _))

theorem simultaneous :
    ∀ᵐ ω ∂source N, ∀ u, fittedError ha S hn u ω = actualPath ha S hn ω := by
  filter_upwards [result_eq ha S hn] with ω hw
  intro u
  exact DFunLike.coe_injective (funext (hw u))

theorem fitted_law (u : ℝ) : (source N).map (fittedError ha S hn u) =
    (source N).map (actualPath ha S hn) :=
  Measure.map_congr ((simultaneous ha S hn).mono fun _ hw => hw u)

theorem fitted_panel {ι : Type} [Fintype ι] (u : ℝ) (s : ι → ℝ) :
    (source N).map (fun ω i => fittedError ha S hn u ω (s i)) =
      ((horizon ha S hn).panel s : Measure (ι → ℝ)) := by
  rw [← actual_panel]
  apply Measure.map_congr
  filter_upwards [result_eq ha S hn] with ω hw
  exact funext fun i => hw u (s i)

theorem simultaneous_zeros :
    ∀ᵐ ω ∂source N, ∀ u l r,
      Mesh.roots (fun t => result ha S hn u ω t - u) l r = (actual ha S hn).zeroCount l r ω := by
  filter_upwards [result_eq ha S hn] with ω hw
  intro u l r
  have he (t) : (actual ha S hn).Z t ω = 0 ↔ result ha S hn u ω t - u = 0 := by
    rw [← hw u t,mul_eq_zero,or_iff_right (factor_pos ha S hn t).ne']
  simp only [ScoreCurve.zeroCount,Mesh.roots,he]

theorem fitted_mean (u : ℝ) {l r : ℝ} (h : l < r) :
    (∫⁻ ω, Mesh.roots (fun t => result ha S hn u ω t - u) l r ∂source N) =
      Wiener.expectedTotal ha N S l r u := by
  rw [lintegral_congr_ae (show (fun ω => Mesh.roots (fun t => result ha S hn u ω t - u) l r)
    =ᵐ[source N] (actual ha S hn).zeroCount l r from
      (simultaneous_zeros ha S hn).mono fun _ hw => hw u l r),
    (actual ha S hn).rice h,Wiener.expectedTotal_eq ha S hn u h]
  rfl

assert_kernel_only fitted_law
assert_kernel_only fitted_panel
assert_kernel_only simultaneous_zeros
assert_kernel_only fitted_mean
end TetraStereo.Engine.RingSaddle.Vary.Anchor
