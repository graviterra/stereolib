import TetraStereo.Engine.RingRotorSplitMatrixCurveFinite

/-! # A single actual score curve for any nonempty molecular clock -/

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

def source : Option ℕ → Measure Bath
  | some n => bath n
  | none => stream

instance prob (N : Option ℕ) : IsProbabilityMeasure (source N) := by
  cases N <;> unfold source <;> infer_instance

variable {a : ℝ} (ha : 0 < a) (S : ℕ → ℝ) {N : Option ℕ} (hn : covers 1 N)

def trajectory : Option ℕ → ℝ → Bath → ℝ
  | some n => normalized (segment (clock ha S) 0 n)
  | none => fun t ω => fullPath (clock ha S) 0 ω t

include hn in
theorem realization :
    ∃ E : ScoreCurve (source N), E.K = tail ha S 0 N ∧ E.Z = trajectory ha S N := by
  cases N with
  | none => exact ⟨ScoreCurve.streamCurve (clock ha S) 0 (regular ha S hn).2,rfl,rfl⟩
  | some n =>
    let xs := segment (clock ha S) 0 n
    obtain ⟨A,hA⟩ := Ladder.spectrum ha S (hn n rfl)
    have hi (t) : A.info t = record xs (noise t) := by
      simp only [xs,segment_record,noise,hA,tail,Nat.sub_zero]
    have hp (t) : 0 < record xs (noise t) := (A.info_pos t).trans_eq (hi t)
    have hs : source (some n) = bath xs.length := by rw [source,show xs.length = n from segment_size ..]
    rw [hs]
    exact ⟨processCurve A xs hp hi (regular ha S hn).2 hA,rfl,rfl⟩

private def realize {μ : Measure Bath} (K : Inverse.Curve) (Z : ℝ → Bath → ℝ)
    (h : ∃ E : ScoreCurve μ, E.K = K ∧ E.Z = Z) : ScoreCurve μ where
  K := K
  good := by rw [← h.choose_spec.1]; exact h.choose.good
  Z := Z
  measurable_Z := by rw [← h.choose_spec.2]; exact h.choose.measurable_Z
  Z_continuous := by rw [← h.choose_spec.2]; exact h.choose.Z_continuous
  both := by rw [← h.choose_spec.2]; exact h.choose.both
  zero := by rw [← h.choose_spec.2]; exact h.choose.zero
  pair := by simpa only [h.choose_spec.1,h.choose_spec.2] using h.choose.pair
  bound := by rw [← h.choose_spec.1]; exact h.choose.bound

def actual : ScoreCurve (source N) :=
  realize (tail ha S 0 N) (trajectory ha S N) (realization ha S hn)

assert_kernel_only realization
assert_kernel_only actual
end TetraStereo.Engine.RingSaddle.Vary.Anchor
