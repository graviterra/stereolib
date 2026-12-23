import TetraStereo.Engine.RingRotorSplitMatrixCurvePanel

/-! # The actual normalized trajectory equals the estimation error at each fixed level -/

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

def factor (N : Option ℕ) (t : ℝ) := √(tail ha S 0 N (noise t))

include hn in
theorem factor_pos (t : ℝ) : 0 < factor ha S N t :=
  sqrt_pos.mpr ((regular ha S hn).2.positive _ (noise_pos _))

include hn in
theorem factor_cont : Continuous (factor ha S N) := by
  refine Continuous.sqrt ?_
  exact continuous_iff_continuousAt.mpr fun t =>
    ((regular ha S hn).2.analytic _ (noise_pos t)).continuousAt.comp noise_cont.continuousAt

def fitPath (u : ℝ) (ω : Bath) : C(ℝ,ℝ) :=
  ⟨fun t => u + (actual ha S hn).Z t ω / factor ha S N t,
    continuous_const.add (((actual ha S hn).Z_continuous ω).div
      (factor_cont ha S hn) (fun t => (factor_pos ha S hn t).ne'))⟩

def observe : Option ℕ → ℝ → ℝ → Bath → Record
  | some n => fun t => read (noise t) (segment (clock ha S) 0 n)
  | none => fun t => observed (clock ha S) (noise t) 0

def estimate : Option ℕ → ℝ → Record → ℝ
  | some n => fitted (segment (clock ha S) 0 n)
  | none => regression (clock ha S) 0

theorem observe_meas (N : Option ℕ) (t u : ℝ) : Measurable (observe ha S N t u) := by
  cases N
  · exact observed_meas ..
  exact read_meas ..

theorem estimate_meas (N : Option ℕ) (t : ℝ) : Measurable (estimate ha S N t) := by
  cases N
  · exact regression_meas ..
  exact (score_meas ..).div_const _

theorem fit_level (t : ℝ) : ∀ᵐ ω ∂source N, ∀ u : ℝ,
    estimate ha S N t (observe ha S N t u ω) = fitPath ha S hn u ω t := by
  cases N with
  | none => exact regression_eq (clock ha S) 0 t
  | some n =>
    let xs := segment (clock ha S) 0 n
    have hi : record xs = tail ha S 0 (some n) := by rw [segment_record,tail,Nat.sub_zero]
    have hp (s : ℝ) : 0 < record xs (noise s) := by rw [hi]; exact (regular ha S hn).2.positive _ (noise_pos _)
    refine ae_of_all _ fun ω u => ?_
    change fitted xs t (read (noise t) xs u ω) = u + normalized xs t ω / √(tail ha S 0 (some n) (noise t))
    rw [← normalized_eq xs hp u,← hi,mul_div_cancel_left₀ _ (sqrt_pos.mpr (hp t)).ne',deviation]
    ring

assert_kernel_only fit_level
end TetraStereo.Engine.RingSaddle.Vary.Anchor
