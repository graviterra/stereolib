import TetraStereo.Engine.RingRotorSplitBiasNewRIndex
import TetraStereo.Engine.RingRotorSplitMatrixProbeIndex

/-! # Canonical separating sites are off the turns and have their own labels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral Response.Clock Profile.Block Wiener

variable {b d : ℝ} {f : ℝ → ℝ}

theorem panel_off (hd : b < d) (hs : strictOn f b d)
    (i : Fin ((marks f b d).1+1)) :
    panelSites f b d i ∉ turnSetList f b d := by
  intro hi
  obtain ⟨j,hj⟩ := (indices f b d).surjective ⟨_,hi⟩
  have he : numbered f b d j = panelSites f b d i := congrArg Subtype.val hj
  have hu := probe_window hs j
  rw [he] at hu
  have hm : StrictMono (panelSites f b d) := (numbered_partition hd hs).mono
  rcases le_or_gt i j.castSucc with h|h
  · exact hu.1.not_ge (hm.monotone h)
  · exact hu.2.not_ge (hm.monotone (show j.succ ≤ i from h))

theorem panel_index (hs : strictOn f b d) (i : Fin ((marks f b d).1+1)) :
    probeIndex (turnSetList f b d) (panelSites f b d i) = i := by
  let I := Fin ((marks f b d).1+1)
  let h : I → I := fun j => probeIndex (turnSetList f b d) (panelSites f b d j)
  have hh : StrictMono h := by
    refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
    have hz := probe_window hs j
    have hm : numbered f b d j ∈ turnSetList f b d := (indices f b d j).property
    refine Finset.card_lt_card ⟨?_,?_⟩
    · intro z he
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨ha,hb.trans (hz.1.trans hz.2)⟩
    · intro he
      have ht := he (Finset.mem_filter.mpr ⟨hm,hz.2⟩)
      exact hz.1.not_gt (Finset.mem_filter.mp ht).2
  exact le_antisymm hh.apply_le hh.le_apply

assert_kernel_only panel_off
assert_kernel_only panel_index
end TetraStereo.Engine.RingSaddle.Vary.Anchor
