import TetraStereo.Engine.RingRotorSplitLadderFit
import TetraStereo.Engine.RingRotorSplitBiasNewRActual
import TetraStereo.Engine.RingRotorSplitMatrixAnchorScaled

/-! # Simultaneous crossings for the normalized finite physical trajectory -/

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

local instance actualMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance actualBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {ι : Type} [Fintype ι] (A : Experiment ι)
  (xs : List Pair) (hp : ∀ t, 0 < record xs (noise t))
  (hi : ∀ t, A.info t = record xs (noise t))

include A hp hi in
theorem process_swing {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ ω ∂bath xs.length, ∀ s x t : ℝ, s < x → x < t → normalized xs x ω = 0 →
      ∃ y ∈ Ioo s t, b * normalized xs y ω < 0 := by
  have h (a c : ℚ) : ∀ᵐ ω ∂bath xs.length,
      processPath xs hp ω ∉ contact (Icc (a:ℝ) (c:ℝ)) b := by
    have hm := (contact_closed (isCompact_Icc (a := (a:ℝ)) (b := (c:ℝ))) b).measurableSet
    rw [ae_iff]
    simp only [not_not]
    change bath xs.length (processPath xs hp ⁻¹' contact (Icc (a:ℝ) (c:ℝ)) b) = 0
    rw [← Measure.map_apply (process_meas xs hp) hm, common_path A xs hp hi,
      Measure.map_apply (spectral_meas A) hm]
    exact A.touch_null _ isCompact_Icc b hb
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (h a))] with ω hw
  intro s x t hs ht hz
  obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn hs
  obtain ⟨c,h₃,h₄⟩ := exists_rat_btwn ht
  by_contra! hn
  exact hw a c ⟨⟨x,⟨h₂.le,h₃.le⟩,hz⟩,
    fun y hy => hn y ⟨h₁.trans_le hy.1,hy.2.trans_lt h₄⟩⟩

include A hp hi in
theorem process_both :
    ∀ᵐ ω ∂bath xs.length, Mesh.Both (fun t => normalized xs t ω) := by
  filter_upwards [process_swing A xs hp hi one_ne_zero,
    process_swing A xs hp hi (show (-1:ℝ) ≠ 0 by norm_num)] with ω hn hp'
  intro a b
  constructor
  · rintro ⟨x,⟨ha,hb⟩,hx⟩
    obtain ⟨y,hy,hy'⟩ := hn a x b ha hb hx
    obtain ⟨z,hz,hz'⟩ := hp' a x b ha hb hx
    exact ⟨y,hy,z,hz,by simpa using hy',by simpa using hz'⟩
  rintro ⟨y,hy,z,hz,hn',hp''⟩
  let f := processPath xs hp ω
  have hzero : (0 : ℝ) ∈ Ioo (f y) (f z) := ⟨hn',hp''⟩
  rcases le_total y z with h|h
  · obtain ⟨x,hx,hh⟩ := intermediate_value_Ioo h f.continuous.continuousOn hzero
    exact ⟨x,⟨hy.1.trans hx.1,hx.2.trans hz.2⟩,hh⟩
  obtain ⟨x,hx,hh⟩ := intermediate_value_Ioo' h f.continuous.continuousOn hzero
  exact ⟨x,⟨hz.1.trans hx.1,hx.2.trans hy.2⟩,hh⟩

assert_kernel_only process_swing
assert_kernel_only process_both
end TetraStereo.Engine.RingSaddle.Vary.Anchor
