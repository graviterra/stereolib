import TetraStereo.Engine.RingRotorSplitBiasNewRAccuracy

/-! # Moving probes converging to the canonical partition -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

variable {A : ℕ → Fin ((marks f b d).1+1) → ℝ}

theorem moving_partition (hs : strictOn f b d) (ha : Tendsto A atTop (𝓝 (panelSites f b d)))
    (hi : ∀ᶠ n in atTop, ∀ i, A n i ∈ Icc b d) :
    ∀ᶠ n in atTop, Partition f b d (A n) := by
  have hx : ∀ᶠ n in atTop, ∀ i, numbered f b d i ∈ Ioo (A n i.castSucc) (A n i.succ) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨h₁,h₂⟩ := probe_window hs i
    exact ((tendsto_pi_nhds.mp ha i.castSucc).eventually (gt_mem_nhds h₁)).and
      ((tendsto_pi_nhds.mp ha i.succ).eventually (lt_mem_nhds h₂))
  filter_upwards [hx,hi] with n h' h''
  exact ⟨Fin.strictMono_iff_lt_succ.mpr fun i => (h' i).1.trans (h' i).2,h'',
    fun i => ⟨_,h' i,_,(indexed_turn hs i).2⟩,rfl⟩

theorem moving_capture (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (hA : Tendsto A atTop (𝓝 (panelSites f b d)))
    (hi : ∀ᶠ n in atTop, ∀ i, A n i ∈ Icc b d) :
    Tendsto (fun n => (source (N n)).real {ω | ¬ (actual ha (S n) (hn n)).covered
      (b*L n) (d*L n) (leftProbes (A n) (L n)) (rightProbes (A n) (L n)) ω})
      atTop (𝓝 0) := by
  refine ScoreCurve.capture (fun n => actual ha (S n) (hn n)) _ _ _ _
    ((moving_partition hs hA hi).mono fun n h' =>
      ⟨mul_lt_mul_of_pos_right hd (h.scale n),h'.probes (h.scale n)⟩) ?_ ?_
  · rw [Fintype.card_fin]
    exact hs.angular_limit ha h hf hN hd.le
  intro i
  obtain ⟨hl,hr⟩ := probe_window hs i
  obtain ⟨l,hl₁,hl₂⟩ := exists_between hl
  obtain ⟨r,hr₁,hr₂⟩ := exists_between hr
  have hx := (indexed_turn hs i).2.decorrelate (fun n => actual ha (S n) (hn n)) ha h hf hN
    (Eventually.of_forall fun _ => rfl) (show numbered f b d i ∈ Ioo l r from ⟨hl₂,hr₁⟩)
  have hu := hx.const_mul 2
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by unfold ScoreCurve.covariance Spectral.mix; positivity) ?_
  filter_upwards [(tendsto_pi_nhds.mp hA i.castSucc).eventually (gt_mem_nhds hl₁),
    (tendsto_pi_nhds.mp hA i.succ).eventually (lt_mem_nhds hr₂)] with n hh hm
  exact wider (actual ha (S n) (hn n))
    (mul_le_mul_of_nonneg_right hh.le (h.scale n).le)
    (mul_le_mul_of_nonneg_right (hl₂.trans hr₁).le (h.scale n).le)
    (mul_le_mul_of_nonneg_right hm.le (h.scale n).le)

assert_kernel_only moving_capture
end TetraStereo.Engine.RingSaddle.Vary.Anchor
