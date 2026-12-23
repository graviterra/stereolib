import TetraStereo.Engine.RingRotorSplitMatrixAnchorLabels

/-! # Interior anchors in intervals separated by switches -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor

open Launch (normal)
open Launch.FiniteShift (standard)
variable {ι : Type} [Fintype ι]

open Spectral
open Launch (stream bath Bath)
open Inverse (Pair infoAt record info_pos record_pos)
open TetraStereo.Engine.RingSaddle.Profile (energy)

variable {H : ℕ → Horizon} {L s t : ℕ → ℝ} {x y a b : ℝ}

theorem large {u : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    (hu : Tendsto (fun n => u n / L n) atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto u atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (hl.const_mul_atTop (half_pos ha))
  filter_upwards [hl.eventually (eventually_gt_atTop 0),
    hu.eventually (lt_mem_nhds (half_lt_self ha))] with n hn hv
  exact ((lt_div_iff₀ hn).mp hv).le

theorem across_scale (hl : Tendsto L atTop atTop)
    (hs : Tendsto (fun n => s n / L n) atTop (𝓝 x))
    (ht : Tendsto (fun n => t n / L n) atTop (𝓝 y))
    (ha : Tendsto (fun n => (H n).height (s n) / L n) atTop (𝓝 a))
    (hb : Tendsto (fun n => (H n).height (t n) / L n) atTop (𝓝 b))
    (hp : a < b) (hq : b-a < y-x) : Across H s t := by
  have hv : Tendsto (fun n => gain H s t n / L n) atTop (𝓝 (b-a)) := by
    simp only [gain,sub_div]
    exact hb.sub ha
  refine ⟨large hl hv (sub_pos.mpr hp), large hl ?_ (sub_pos.mpr hq)⟩
  simp only [complement,sub_div]
  exact (ht.sub hs).sub hv

theorem plateau {c : ℕ → ℝ} (up : Bool)
    (hs : Tendsto (fun n => (H n).height (s n) -
      ((if up then s n else 0)+c n)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (H n).height (t n) -
      ((if up then t n else 0)+c n)) atTop (𝓝 0)) : Same H s t := by
  cases up
  · left
    have he := ht.sub hs
    rw [sub_zero] at he
    refine he.congr fun n => ?_
    simp [gain]
  · right
    have he := hs.sub ht
    rw [sub_zero] at he
    refine he.congr fun n => ?_
    simp only [complement,gain,↓reduceIte]
    ring

theorem interior {s : ℕ → ι → ℝ} {x a : ι → ℝ} (hl : Tendsto L atTop atTop)
    (hx : ∀ i, Tendsto (fun n => s n i / L n) atTop (𝓝 (x i)))
    (ha : ∀ i, Tendsto (fun n => (H n).height (s n i) / L n) atTop (𝓝 (a i)))
    (h : ∀ i j, i ≠ j → a j ≠ a i ∧ (a i < a j → a j-a i < x j-x i)) :
    Tendsto (fun n => (H n).panel (s n)) atTop
      (𝓝 (⟨standard ι, inferInstance⟩ : ProbabilityMeasure (ι → ℝ))) := by
  refine separated H s (fun i j hij => ?_)
  obtain ⟨hp,hu⟩ := h i j hij
  rcases hp.lt_or_gt with ha'|ha'
  · exact Or.inr (across_scale hl (hx j) (hx i) (ha j) (ha i) ha' ((h j i hij.symm).2 ha'))
  exact Or.inl (across_scale hl (hx i) (hx j) (ha i) (ha j) ha' (hu ha'))

assert_kernel_only across_scale
assert_kernel_only plateau
assert_kernel_only interior
end TetraStereo.Engine.RingSaddle.Vary.Anchor
