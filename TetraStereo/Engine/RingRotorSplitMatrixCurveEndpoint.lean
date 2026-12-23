import TetraStereo.Engine.RingRotorSplitMatrixCurveMiss

/-! # A quantitative miss probability for the estimator on the actual clock -/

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
open TetraStereo.Engine.RingSaddle.Profile (Matches align logistic)
variable {l r c m ε τ : ℝ} {up : Bool}

theorem fitted_misses (u : ℝ) (h : l < r)
    (hc : Matches (tail ha S 0 N) up c m l r ε)
    (ht : ∀ x ∈ Icc l r, |align up (Profile.slope (tail ha S 0 N)) x - logistic c x| ≤ τ) :
    (source N).real {ω |
      (if (result ha S hn u ω l - u) * (result ha S hn u ω r - u) < 0
        then (1:ℝ≥0∞) else 0) < Mesh.roots (fun t => result ha S hn u ω t - u) l r} ≤
      ((r-l)*√τ + arcsin (min 1 (exp (l-c) + exp (c-r) + (exp (2*ε)-1))))/π := by
  refine le_trans (le_of_eq ?_) ((actual ha S hn).endpoint_bound h hc ht)
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [simultaneous_zeros ha S hn,result_eq ha S hn] with ω hw hω
  simp only [setOf,ScoreCurve.misses,hw u l r,← hω u l,← hω u r]
  have hp := mul_pos (factor_pos ha S hn l) (factor_pos ha S hn r)
  have he (x : ℝ) : factor ha S N l * factor ha S N r * x < 0 ↔ x < 0 := by
    rw [mul_neg_iff]; simp [hp,hp.not_gt]
  rw [mul_mul_mul_comm]
  simp only [he]

assert_kernel_only fitted_misses
end TetraStereo.Engine.RingSaddle.Vary.Anchor
