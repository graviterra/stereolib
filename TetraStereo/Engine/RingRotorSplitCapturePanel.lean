import TetraStereo.Engine.RingRotorSplitCaptureSigns

/-! # Anchor panels separated by a strict turn have independent Gaussian limits -/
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

def SplitBy (f : ℝ → ℝ) (a : Fin (k+1) → ℝ) : Prop :=
  ∀ i : Fin k, ∃ z ∈ Ioo (a i.castSucc) (a i.succ), ∃ up, SignedTurn f z up

theorem split_pair (hs : SplitBy f a) (hm : StrictMono a) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) {i j : Fin (k+1)} (hij : i < j) :
    Tendsto (fun n => (actual ha (S n) (hn n)).covariance (a i*L n) (a j*L n))
      atTop (𝓝 0) := by
  let p : Fin k := ⟨i.val, by omega⟩
  obtain ⟨z,hz,up,ht⟩ := hs p
  have h' : z ∈ Ioo (a i) (a j) :=
    ⟨hz.1,hz.2.trans_le (hm.monotone (show p.succ ≤ j from hij))⟩
  exact ht.decorrelate (fun n => actual ha (S n) (hn n)) ha h hf hN
    (Eventually.of_forall fun _ => rfl) h'

theorem split_limit (hs : SplitBy f a) (hm : StrictMono a) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) :
    Tendsto (fun n => (horizon ha (S n) (hn n)).panel (fun i => a i*L n))
      atTop (𝓝 (⟨standard _,inferInstance⟩ : ProbabilityMeasure (Fin (k+1) → ℝ))) := by
  let H n := horizon ha (S n) (hn n)
  refine independent (fun n => (H n).gaussian (fun i => a i*L n))
    (fun n i => (H n).corr_self _) ?_
  have hl (i j : Fin (k+1)) (hij : i < j) :
      Tendsto (fun n => (H n).corr (a i*L n) (a j*L n)) atTop (𝓝 0) := by
    simp only [H,Horizon.corr,Horizon.height,horizon_info]
    exact split_pair ha hn hs hm h hf hN hij
  intro i j hij
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact hl i j h'
  · exact (hl j i h').congr fun n => (H n).corr_symm _ _

assert_kernel_only split_limit
end TetraStereo.Engine.RingSaddle.Vary.Anchor
