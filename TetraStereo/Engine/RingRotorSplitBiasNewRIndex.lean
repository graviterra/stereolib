import TetraStereo.Engine.RingRotorSplitCaptureNumbered
import TetraStereo.Engine.RingRotorSplitBiasNewRMarked

/-! # Turns in canonical order and isolation by common probes -/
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

def panelSites (f : ℝ → ℝ) (b d : ℝ) :=
  probes b d (numbered f b d)

def indices (f : ℝ → ℝ) (b d : ℝ) :=
  (turnSetList f b d).orderIsoOfFin (show (turnSetList f b d).card = (marks f b d).1 by rfl)

theorem true_turns (hs : strictOn f b d) :
    (∀ i ∈ turnSetList f b d, i ∈ Ioo b d ∧ SignedTurn f i (rising f i)) ∧
    ∀ i ∈ Icc b d, i ∉ turnSetList f b d → SteadyAt f i := by
  obtain ⟨A,he,hA,hB⟩ := hs
  rw [show turnSetList f b d = A by simp [turnSetList,← he]]
  exact ⟨hA,hB⟩

theorem indexed_turn (hs : strictOn f b d) (i : Fin (marks f b d).1) :
    numbered f b d i ∈ Ioo b d ∧
      SignedTurn f (numbered f b d i) (rising f (numbered f b d i)) :=
  (true_turns hs).1 _ ((indices f b d) i).property

theorem probe_window (hs : strictOn f b d) (i : Fin (marks f b d).1) :
    numbered f b d i ∈ Ioo (panelSites f b d i.castSucc) (panelSites f b d i.succ) :=
  dividers (fun _ _ h => (indices f b d).strictMono h) (fun j => (indexed_turn hs j).1) i

theorem isolated (hd : b < d) (hs : strictOn f b d) (i : Fin (marks f b d).1)
    (x : ℝ) (hx : x ∈ Icc (panelSites f b d i.castSucc) (panelSites f b d i.succ))
    (hne : x ≠ numbered f b d i) : SteadyAt f x := by
  have H := numbered_partition hd hs
  apply (true_turns hs).2 x ⟨(H.inside i.castSucc).1.trans hx.1,hx.2.trans (H.inside i.succ).2⟩
  intro h
  obtain ⟨j,hj⟩ := (indices f b d).surjective ⟨x,h⟩
  have he : numbered f b d j = x := congrArg Subtype.val hj
  have hu := probe_window hs j
  rw [he] at hu
  rcases lt_trichotomy i j with h|h|h
  · exact (not_lt.mpr (hx.2.trans (H.mono.monotone (show i.succ ≤ j.castSucc from h)))) hu.1
  · exact hne (h.symm ▸ he.symm)
  exact (not_lt.mpr ((H.mono.monotone (show j.succ ≤ i.castSucc from h)).trans hx.1)) hu.2

assert_kernel_only isolated
end TetraStereo.Engine.RingSaddle.Vary.Anchor
