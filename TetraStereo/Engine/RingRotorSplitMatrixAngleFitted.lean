import TetraStereo.Engine.RingRotorSplitMatrixAngleCard

/-! # Three lower bounds for the estimator itself, including its actual zero-set cardinality -/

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

variable {a : ℝ} (ha : 0 < a) (S : ℕ → ℝ) {N : Option ℕ} (hn : covers 1 N)
variable {s t d : ℝ}

def hitTimes (u s t : ℝ) (ω : Bath) :=
  {x ∈ Ioo s t | result ha S hn u ω x = u}

def changesSign (u s t : ℝ) :=
  (source N).real {ω | (result ha S hn u ω s - u) * (result ha S hn u ω t - u) < 0}

def hitChance (u s t : ℝ) :=
  (source N).real {ω | (hitTimes ha S hn u s t ω).Nonempty}

def expectedHits (u s t : ℝ) :=
  ∫ ω, ((hitTimes ha S hn u s t ω).ncard : ℝ) ∂source N

theorem hitTimes_eq :
    ∀ᵐ ω ∂source N, ∀ u s t, hitTimes ha S hn u s t ω =
      (actual ha S hn).places s t ω := by
  filter_upwards [result_eq ha S hn] with ω hw
  intro u s t
  ext x
  simp only [hitTimes,ScoreCurve.places,mem_setOf_eq,← hw u x,
    mul_eq_zero,or_iff_right (factor_pos ha S hn x).ne',sub_eq_zero]

theorem finite_hits (h : s < t) :
    ∀ᵐ ω ∂source N, ∀ u, (hitTimes ha S hn u s t ω).Finite ∧
      Mesh.roots (fun x => result ha S hn u ω x - u) s t = (hitTimes ha S hn u s t ω).ncard := by
  filter_upwards [hitTimes_eq ha S hn,simultaneous_zeros ha S hn,
    (actual ha S hn).finite_places h] with ω hw hz hc
  intro u
  rw [hw u s t,hz u s t]
  exact hc

theorem expectedHits_eq (u : ℝ) (h : s < t) :
    expectedHits ha S hn u s t = ∫ x in s..t, (actual ha S hn).pace x := by
  rw [← (actual ha S hn).places_mean h]
  apply integral_congr_ae
  filter_upwards [hitTimes_eq ha S hn] with ω hw
  rw [hw]

theorem crossing_lower (u : ℝ) (h : s < t) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : (actual ha S hn).Passage s t d) :
    1/2 - 2*arcsin (√d)/π ≤ changesSign ha S hn u s t ∧
    changesSign ha S hn u s t ≤ hitChance ha S hn u s t ∧
    hitChance ha S hn u s t ≤ expectedHits ha S hn u s t := by
  let E := actual ha S hn
  have hc : changesSign ha S hn u s t = (source N).real {ω | E.Z s ω * E.Z t ω < 0} := by
    apply measureReal_congr
    filter_upwards [result_eq ha S hn] with ω hw
    have h0 := mul_pos (factor_pos ha S hn s) (factor_pos ha S hn t)
    simp only [setOf,E,← hw u s,← hw u t]
    have he (x : ℝ) : factor ha S N s * factor ha S N t * x < 0 ↔ x < 0 := by
      rw [mul_neg_iff]; simp [h0,h0.not_gt]
    rw [mul_mul_mul_comm,he]
  have hh : hitChance ha S hn u s t = (source N).real {ω | ∃ x ∈ Ioo s t, E.Z x ω = 0} := by
    apply measureReal_congr
    filter_upwards [hitTimes_eq ha S hn] with ω hw
    simp only [setOf,hw u s t]
    rfl
  rw [hc,hh,expectedHits_eq ha S hn u h]
  have hf := E.forced h hd hd' hp
  exact ⟨hf.1,hf.2.1,E.hit_le_mean h⟩

assert_kernel_only finite_hits
assert_kernel_only expectedHits_eq
assert_kernel_only crossing_lower
end TetraStereo.Engine.RingSaddle.Vary.Anchor
