import TetraStereo.Engine.RingRotorSplitCaptureIntegral
import TetraStereo.Engine.RingRotorSplitBiasNewRWeak

/-! # A test of the marked velocity curve on every stratum of the switch count -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
local instance stratifiedSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance stratifiedBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem tracked_markings (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (φ : Test k) :
    Tendsto (fun n => probeValue ha (hn n) b d (L n) φ (S n)
      (packet (response ha S N n) (L n) b d)) atTop (𝓝 (limitValue φ (marks f b d))) := by
  let P n := packet (response ha S N n) (L n) b d
  have hp : Tendsto P atTop (𝓝 (marks f b d)) := (hs.transfer ha h hf hN hd.le).2
  have he : ∀ᶠ n in atTop, (P n).1 = (marks f b d).1 :=
    hp.fst_nhds.eventually ((isOpen_discrete {(marks f b d).1}).mem_nhds (mem_singleton _))
  by_cases hq : (marks f b d).1 = k
  · subst k
    have hc := packet_centers ha h hf hN hd hs
    have hdv := packet_dividers ha h hf hN hd hs
    have ht := hc.joint ha hn h hf hN hd hs hdv
      ((divider_partition hd hs hdv).mono fun _ hh => hh.inside)
    have hh := display_integral (N := N) (fun n => (displayed_meas ..).comp
      (actualPath_meas ha (S n) (hn n))) hp ht φ
    rw [limitValue,if_pos rfl]
    refine hh.congr' (he.mono fun n h' => ?_)
    simp only [probeValue,show (packet (response ha S N n) (L n) b d).1 =
      (marks f b d).1 from h',↓reduceIte]
    rfl
  · rw [limitValue,if_neg hq]
    refine tendsto_const_nhds.congr' (he.mono fun n h' => ?_)
    exact (if_neg (show (P n).1 ≠ k by rwa [h'])).symm

assert_kernel_only tracked_markings
end TetraStereo.Engine.RingSaddle.Vary.Anchor
