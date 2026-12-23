import TetraStereo.Engine.RingRotorSplitMatrixAnchorNormal

/-! # The two complementary log-precision increments separate the labels -/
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

theorem near_estimate (d h : ℝ) :
    exp (-|h|) ≤ Spectral.mix d h ∧ Spectral.mix d h ≤ exp |h| := by
  have he : Spectral.mix d 0 = 1 := by
    simp [Spectral.mix,(show 1+exp (-d) ≠ 0 by positivity)]
  have hu := compare_mix (d := d) (h := h) (k := 0) (e := |h|) (by simp)
  have hl := compare_mix (d := d) (h := 0) (k := h) (e := |h|) (by simp)
  rw [he,mul_one] at hu
  rw [he] at hl
  refine ⟨?_,hu⟩
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _),mul_comm]
  exact hl

theorem mix_near {d h : ℕ → ℝ} (ha : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => Spectral.mix (d n) (h n)) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => exp (-|h n|)) atTop (𝓝 1) := by simpa using ha.abs.neg.rexp
  have hu : Tendsto (fun n => exp |h n|) atTop (𝓝 1) := by simpa using ha.abs.rexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => (near_estimate _ _).1) (fun n => (near_estimate _ _).2)

theorem mix_far {d h : ℕ → ℝ} (ha : Tendsto h atTop atTop)
    (hb : Tendsto (fun n => d n - h n) atTop atTop) :
    Tendsto (fun n => Spectral.mix (d n) (h n)) atTop (𝓝 0) := by
  have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ha)).add
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hb))
  simp only [zero_add, Function.comp_def] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => by unfold Spectral.mix; positivity)
    (fun n => div_le_self (by positivity) (le_add_of_nonneg_right (exp_pos _).le))

def gain (H : ℕ → Horizon) (s t : ℕ → ℝ) (n : ℕ) :=
  (H n).height (t n) - (H n).height (s n)

def complement (H : ℕ → Horizon) (s t : ℕ → ℝ) (n : ℕ) :=
  t n - s n - gain H s t n

def Same (H : ℕ → Horizon) (s t : ℕ → ℝ) :=
  Tendsto (gain H s t) atTop (𝓝 0) ∨ Tendsto (complement H s t) atTop (𝓝 0)

def Across (H : ℕ → Horizon) (s t : ℕ → ℝ) :=
  Tendsto (gain H s t) atTop atTop ∧ Tendsto (complement H s t) atTop atTop

variable {H : ℕ → Horizon} {s t : ℕ → ℝ}

theorem Same.limit (h : Same H s t) :
    Tendsto (fun n => (H n).corr (s n) (t n)) atTop (𝓝 1) := by
  rcases h with ha|ha
  · exact mix_near (d := fun n => t n - s n) ha
  refine (mix_near (d := fun n => t n - s n) ha).congr fun n => ?_
  simp only [Horizon.corr,Spectral.mix,complement,sub_sub_cancel,gain]
  rw [add_comm]

theorem Across.limit (h : Across H s t) :
    Tendsto (fun n => (H n).corr (s n) (t n)) atTop (𝓝 0) :=
  mix_far (d := fun n => t n-s n) h.1 h.2

assert_kernel_only Same.limit
assert_kernel_only Across.limit
end TetraStereo.Engine.RingSaddle.Vary.Anchor
