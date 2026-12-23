import TetraStereo.Engine.RingRotorSplitMatrixAngleOne

/-! # Simultaneous attainment of the sign, crossing and cardinality bounds -/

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

open TetraStereo.Engine.RingSaddle.Profile (model model_slope logistic oriented)
open Spectral.Experiment (idealPace ideal_cont logistic_pace)

theorem profile_ends (hd : 0 < d) (hd' : d < 1/2) :
    ∃ s : ℝ, s < -s ∧ logistic 0 s = d ∧ logistic 0 (-s) = 1-d ∧
      arctan (exp s) = arcsin (√d) := by
  have hu : 0 < 1-d := by linarith
  let s := log (d/(1-d))/2
  have h₁ : log (d/(1-d)) < 0 := log_neg (div_pos hd hu)
    ((div_lt_one hu).mpr (by linarith))
  have he : exp (2*s) = d/(1-d) := by
    rw [show 2*s = log (d/(1-d)) from mul_div_cancel₀ _ two_ne_zero,exp_log (div_pos hd hu)]
  refine ⟨s,by unfold s; linarith,?_,?_,?_⟩
  · rw [logistic,sub_zero,neg_mul,exp_neg,he]
    field_simp
    ring
  · rw [logistic,sub_zero,neg_mul,mul_neg,neg_neg,he]
    field_simp
    ring
  have h₂ : exp s ^ 2 = d/(1-d) := by rw [sq,← exp_add,← two_mul,he]
  rw [arctan_eq_arcsin]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,sq_sqrt (by positivity),sq_sqrt hd.le,h₂]
  field_simp
  ring

theorem crossing_sharp (u : ℝ) (hd : 0 < d) (hd' : d < 1/2) :
    ∃ s : ℝ, s < -s ∧ (actual ha S single).Passage s (-s) d ∧
      changesSign ha S single u s (-s) = 1/2-2*arcsin (√d)/π ∧
      hitChance ha S single u s (-s) = 1/2-2*arcsin (√d)/π ∧
      expectedHits ha S single u s (-s) = 1/2-2*arcsin (√d)/π := by
  obtain ⟨s,h,hs,ht,hq⟩ := profile_ends hd hd'
  have hp : (actual ha S single).Passage s (-s) d := by
    right
    change Profile.slope (tail ha S 0 (some 1)) s = 1-d ∧
      Profile.slope (tail ha S 0 (some 1)) (-s) = d
    simp only [single_shape,hs,ht,sub_sub_cancel,and_self]
  have hm : expectedHits ha S single u s (-s) = 1/2-2*arcsin (√d)/π := by
    rw [single_mean ha S u h,exp_neg,arctan_inv_of_pos (exp_pos _),hq]
    field_simp
    ring
  obtain ⟨h₁,h₂,h₃⟩ := crossing_lower ha S single u h hd.le (by linarith) hp
  exact ⟨s,h,hp,le_antisymm ((h₂.trans h₃).trans_eq hm) h₁,
    le_antisymm (h₃.trans_eq hm) (h₁.trans h₂),hm⟩

assert_kernel_only profile_ends
assert_kernel_only crossing_sharp
end TetraStereo.Engine.RingSaddle.Vary.Anchor
