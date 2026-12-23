import TetraStereo.Engine.RingRotorSplitCaptureRead
import TetraStereo.Engine.RingRotorSplitCaptureIid

/-! # Stability of the probe partition computed from observed roots -/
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


theorem divider_partition {p : ℕ → Packet} (hd : b < d) (hs : strictOn f b d)
    (ht : Tendsto (fun n => dividersOf (marks f b d).1 b d (p n)) atTop
      (𝓝 (panelSites f b d))) :
    ∀ᶠ n in atTop, Partition f b d (dividersOf (marks f b d).1 b d (p n)) := by
  let k := (marks f b d).1
  let z := numbered f b d
  let a n := dividersOf k b d (p n)
  have hw (i : Fin k) := probe_window hs i
  have hx (i : Fin k) : ∀ᶠ n in atTop, z i ∈ Ioo (a n i.castSucc) (a n i.succ) :=
    ((tendsto_pi_nhds.mp ht i.castSucc).eventually (gt_mem_nhds (hw i).1)).and
      ((tendsto_pi_nhds.mp ht i.succ).eventually (lt_mem_nhds (hw i).2))
  filter_upwards [eventually_all.mpr hx] with n hn
  have hm : StrictMono (a n) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => (hn i).1.trans (hn i).2
  refine ⟨hm,?_,fun i => ⟨z i,hn i,_,(indexed_turn hs i).2⟩,rfl⟩
  intro i
  have hl : a n 0 = b := by simp [a,dividersOf,probes]
  have hr : a n (Fin.last k) ≤ d := by
    simp only [a,dividersOf,probes,Fin.val_last]
    split <;> simp [hd.le]
  exact ⟨hl.ge.trans (hm.monotone (Fin.zero_le _)),(hm.monotone (Fin.le_last _)).trans hr⟩

assert_kernel_only divider_partition
end TetraStereo.Engine.RingSaddle.Vary.Anchor
