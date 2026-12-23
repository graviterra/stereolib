import TetraStereo.Engine.RingRotorSplitBiasNewRNumbered
import TetraStereo.Engine.RingRotorSplitCapturePoisson

/-! # Reading the true centers and their surrounding probes from the observed response packet -/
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

open Response

def atScale (k : ℕ) (x : ℝ) (p : Packet) (i : Fin k) := (p.2.1 i.val).1 * x

def dividersOf (k : ℕ) (b d : ℝ) (p : Packet) := probes b d (fun i : Fin k => (p.2.1 i.val).1)

theorem continuous_scale (k : ℕ) (x : ℝ) : Continuous (atScale k x) :=
  continuous_pi fun i => by unfold atScale; fun_prop

theorem continuous_dividers (k : ℕ) (b d : ℝ) : Continuous (dividersOf k b d) := by
  apply continuous_pi
  intro i
  unfold dividersOf probes
  split <;> [exact continuous_const; split <;> fun_prop]

theorem packet_centers (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) :
    Centers ha S N L f b d (fun n => atScale (marks f b d).1 (L n)
      (packet (response ha S N n) (L n) b d)) := by
  obtain ⟨R,H⟩ := centers ha h hf hN hd hs
  have he : ∀ᶠ n in atTop, atScale (marks f b d).1 (L n)
      (packet (response ha S N n) (L n) b d) = R n := by
    filter_upwards [H.exact] with n hn
    ext i
    have hm : R n i ∈ roots (response ha S N n) (b*L n) (d*L n) := by
      rw [hn.2.1]; exact mem_range_self _
    simp only [atScale,packet,entry,pick_exact hn.1 hn.2.1,dif_pos i.isLt,
      if_pos hm.1.2,div_mul_cancel₀ _ (h.scale n).ne']
  refine ⟨fun i => (H.limit i).congr' (he.mono fun n hh => ?_),?_⟩
  · simp only [hh]
  · filter_upwards [H.exact,he] with n hn he'
    rw [he']
    exact hn

theorem packet_dividers (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) :
    Tendsto (fun n => dividersOf (marks f b d).1 b d
      (packet (response ha S N n) (L n) b d)) atTop (𝓝 (panelSites f b d)) := by
  have he : dividersOf (marks f b d).1 b d (marks f b d) = panelSites f b d := by
    unfold dividersOf panelSites
    congr 1
    ext i
    change ((Profile.Block.limiting (turnSetList f b d) (rising f)).2.1 i.val).1 = _
    have hi : i.val < (turnSetList f b d).card := i.isLt
    simp only [Profile.Block.limiting,dif_pos hi]
    rfl
  rw [← he]
  exact ((continuous_dividers _ _ _).tendsto _).comp (hs.transfer ha h hf hN hd.le).2

assert_kernel_only packet_centers
assert_kernel_only packet_dividers
end TetraStereo.Engine.RingSaddle.Vary.Anchor
