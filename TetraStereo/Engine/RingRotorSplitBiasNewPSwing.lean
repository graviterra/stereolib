import TetraStereo.Engine.RingRotorSplitBiasNewPTouch

/-! # Detecting every zero of the full normalized error by a change of sign -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary
open Spectral
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
variable (S : ℕ → Pair) (i : ℕ)

theorem full_swing {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ ω ∂stream, ∀ s x t : ℝ, s < x → x < t → fullPath S i ω x = 0 →
      ∃ y ∈ Ioo s t, b * fullPath S i ω y < 0 := by
  have h (a c : ℚ) : ∀ᵐ ω ∂stream, fullPath S i ω ∉ contact (Icc (a:ℝ) (c:ℝ)) b :=
    null_contact S i isCompact_Icc hb
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (h a))] with ω hw
  intro s x t hs ht hz
  obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn hs
  obtain ⟨c,h₃,h₄⟩ := exists_rat_btwn ht
  by_contra! hn
  exact hw a c ⟨⟨x,⟨h₂.le,h₃.le⟩,hz⟩,
    fun y hy => hn y ⟨h₁.trans_le hy.1,hy.2.trans_lt h₄⟩⟩

theorem fullPath_both : ∀ᵐ ω ∂stream, Mesh.Both (fullPath S i ω) := by
  filter_upwards [full_swing S i one_ne_zero,full_swing S i (show (-1:ℝ) ≠ 0 by norm_num)]
    with ω hn hp
  intro a b
  constructor
  · rintro ⟨x,⟨ha,hb⟩,hx⟩
    obtain ⟨y,hy,hy'⟩ := hn a x b ha hb hx
    obtain ⟨z,hz,hz'⟩ := hp a x b ha hb hx
    exact ⟨y,hy,z,hz,by simpa using hy',by simpa using hz'⟩
  rintro ⟨y,hy,z,hz,hn',hp'⟩
  have hzero : (0 : ℝ) ∈ Ioo (fullPath S i ω y) (fullPath S i ω z) := ⟨hn',hp'⟩
  rcases le_total y z with h|h
  · obtain ⟨x,hx,hh⟩ := intermediate_value_Ioo h (fullPath S i ω).continuous.continuousOn hzero
    exact ⟨x,⟨hy.1.trans hx.1,hx.2.trans hz.2⟩,hh⟩
  obtain ⟨x,hx,hh⟩ := intermediate_value_Ioo' h (fullPath S i ω).continuous.continuousOn hzero
  exact ⟨x,⟨hz.1.trans hx.1,hx.2.trans hy.2⟩,hh⟩

assert_kernel_only full_swing
assert_kernel_only fullPath_both
end TetraStereo.Engine.RingSaddle.Vary
