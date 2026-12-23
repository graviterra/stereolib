import TetraStereo.Engine.RingRotorSplitMatrixCurveActual

/-! # Finite anchor laws of the actual fitted trajectory, with both horizons -/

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

include hn in
theorem representation :
    ∃ H : Horizon, H.source = source N ∧ H.info = tail ha S 0 N ∧
      ∀ t, ∀ᵐ ω ∂source N, trajectory ha S N t ω = H.Z t ω := by
  cases N with
  | none =>
    exact ⟨.infinite (clock ha S) 0,rfl,rfl,fullPath_eval (clock ha S) 0⟩
  | some n =>
    cases n with
    | zero => exact absurd (hn 0 rfl) (by decide)
    | succ n =>
      let H : Horizon := .finite (clock ha S 0) (segment (clock ha S) 1 n)
      refine ⟨H,?_,?_,fun _ => ae_of_all _ fun _ => rfl⟩
      · change bath (segment (clock ha S) 0 (n+1)).length = bath (n+1)
        rw [segment_size]
      change record (segment (clock ha S) 0 (n+1)) = _
      rw [segment_record,tail,Nat.sub_zero]

def horizon : Horizon := (representation ha S hn).choose

theorem horizon_info : (horizon ha S hn).info = tail ha S 0 N :=
  (representation ha S hn).choose_spec.2.1

variable {ι : Type} [Fintype ι]

theorem actual_panel (s : ι → ℝ) :
    (source N).map (fun ω i => (actual ha S hn).Z (s i) ω) =
      ((horizon ha S hn).panel s : Measure (ι → ℝ)) := by
  have h := (representation ha S hn).choose_spec
  change _ = (horizon ha S hn).source.map (fun ω i => (horizon ha S hn).Z (s i) ω)
  rw [show (horizon ha S hn).source = source N from h.1]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr fun i => h.2.2 (s i)] with ω hω
  exact funext hω

theorem actual_gaussian (s : ι → ℝ) :
    Gaussian ((horizon ha S hn).panel s) (fun i j => (actual ha S hn).covariance (s i) (s j)) := by
  have h := (horizon ha S hn).gaussian s
  simp only [Horizon.corr,Horizon.height,horizon_info] at h
  exact h

assert_kernel_only horizon_info
assert_kernel_only actual_panel
assert_kernel_only actual_gaussian
end TetraStereo.Engine.RingSaddle.Vary.Anchor
