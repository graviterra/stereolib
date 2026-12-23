import TetraStereo.Engine.RingRotorSplitCaptureLimit
import TetraStereo.Engine.RingRotorSplitBiasNewRTrajectory

/-! # Arbitrarily small disjoint windows about the strict turns -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {Ω : Type} [MeasurableSpace Ω] {P : ℕ → Measure Ω} (E : ∀ n, ScoreCurve (P n))
  {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ} {v z α : ℝ} {up : Bool}

theorem SignedTurn.bracket (ha : 0 < α) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (ht' : SignedTurn f z up)
    (hi : ∀ᶠ n in atTop, (E n).K = tail ha (S n) 0 (N n))
    {V : Set ℝ} (hV : V ∈ 𝓝 z) :
    ∃ l e : ℝ, l < z ∧ z < e ∧ Ioo l e ⊆ V ∧
      Tendsto (fun n => (E n).covariance (l*L n) (e*L n)) atTop (𝓝 0) := by
  obtain ⟨U,W,T,a,b,c,p,q,r,hu,hw,hk,hx,hy,hr,ht⟩ := ht'
  obtain ⟨j,k,hj,hk',d,hd,hp⟩ := ht.path h hf hN ha.le hu hw hk hx hy hr
  obtain ⟨l,e,⟨hl,he⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hV (Ioo_mem_nhds hj hk'))
  have hle := Ioo_subset_Ioo_iff (hl.trans he) |>.mp (hsub.trans inter_subset_right)
  refine ⟨l,e,hl,he,hsub.trans inter_subset_left,?_⟩
  let P := switchPatch up (cut L v U) (cut L v W) (cut L v T) j k L
  let C := fun n => (P n).center α (S n)
  have x := hx.rates h hf le_rfl hu ha.le
  rw [cut_zero] at x
  have hz := ht.center x (hy.rates h hf hu.le hw ha.le) (cut L v T) j k
  have hv := (hp 1 one_pos).mono fun n hn => hn.1
  obtain ⟨h₁,h₂⟩ := margins h.large hl he hz
  have hx' : Tendsto (fun n => l*L n-C n) atTop atBot := by
    simpa only [Function.comp_def,neg_sub,C,P] using tendsto_neg_atTop_atBot.comp h₁
  have hy' : Tendsto (fun n => C n-e*L n) atTop atBot := by
    simpa only [Function.comp_def,neg_sub,C,P] using tendsto_neg_atTop_atBot.comp h₂
  let D := fun n => exp (-d*L n)^4
  have ht' : Tendsto D atTop (𝓝 0) := by simpa [D] using (decay hd h.large).pow 4
  have hm : ∀ᶠ n in atTop, Matches (tail ha (S n) 0 (N n)) up (C n)
      ((P n).level α (S n)) (l*L n) (e*L n) (D n) := by
    filter_upwards [hv,ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hh
    intro y hy
    exact hn.matching ha (h.start n) hh.le y ⟨(mul_le_mul_of_nonneg_right hle.1 (h.scale n).le).trans hy.1,
      hy.2.trans ((mul_le_mul_of_nonneg_right hle.2 (h.scale n).le).trans
        (le_add_of_nonneg_right (by norm_num)))⟩
  have hn := (tendsto_exp_atBot.comp hx').add (tendsto_exp_atBot.comp hy')
  have hd' := (Real.continuous_exp.continuousAt.tendsto.comp (ht'.const_mul 2)).sub_const 1
  have hu' := hn.add hd'
  simp only [Function.comp_def,add_zero,mul_zero,exp_zero,sub_self] at hu'
  have hc : Tendsto (fun n => (E n).covariance (l*L n) (e*L n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
      (Eventually.of_forall fun n => by unfold ScoreCurve.covariance Spectral.mix; positivity) ?_
    filter_upwards [hm,hi] with n hn heq
    rw [← heq] at hn
    have ho := mul_le_mul_of_nonneg_right (hl.trans he).le (h.scale n).le
    have hb := (abs_le.mp ((E n).certificate_covariance hn
      (left_mem_Icc.mpr ho) (right_mem_Icc.mpr ho))).2
    have hj := kernel_pair (l*L n-C n) (e*L n-C n)
    rw [neg_sub] at hj
    linarith only [hb,hj]
  exact hc

assert_kernel_only SignedTurn.bracket
end TetraStereo.Engine.RingSaddle.Profile.Block
