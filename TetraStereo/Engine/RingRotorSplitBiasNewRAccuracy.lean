import TetraStereo.Engine.RingRotorSplitBiasNewRGood

/-! # Joint outer probability of the certificates -/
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

variable {R : ℕ → Fin (marks f b d).1 → ℝ} {ε : ℝ}
theorem Centers.accuracy (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (H : Centers ha S N L f b d R) (he : 0 < ε) :
    Tendsto (fun n => source (N n) (accurate (actual ha (S n) (hn n)) b d
      (panelSites f b d) (L n) (R n) ε)ᶜ) atTop (𝓝 0) := by
  obtain ⟨hr,hp⟩ := H.shared ha hn h hf hN hd hs
  have hu := ENNReal.tendsto_ofReal (hp ε he)
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero] at hu
  have hv := ENNReal.Tendsto.mul_const hr (Or.inr (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr (pow_pos he 2)).ne'))
  have hw := hu.add hv
  rw [zero_mul,add_zero] at hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw (fun n => zero_le _) ?_
  intro n
  have hh := inaccurate (actual ha (S n) (hn n)) (R n)
    ((numbered_partition hd hs).probes (h.scale n)) he
  rw [div_eq_mul_inv] at hh
  exact hh

def width (j : ℕ) := 1 / ((j:ℝ)+1)

theorem width_positive (j : ℕ) : 0 < width j := by unfold width; positivity
theorem width_limit : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem width_anti : Antitone width :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

assert_kernel_only Centers.accuracy
end TetraStereo.Engine.RingSaddle.Vary.Anchor
