import TetraStereo.Engine.RingRotorSplitMatrixProbeBothIndex
import TetraStereo.Engine.RingRotorSplitMatrixProbeLaw

/-! # Canonical separating sites and fixed levels converge with the same labels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral Response.Clock Profile.Block Wiener

variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ}
variable {ι : Type} [Fintype ι]

theorem both_probes (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
    (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (hd : b < d)
    (hA : strictOn f b d) (t : ι → ℝ) (ht : ∀ i, t i ∈ Ioo b d)
    (hz : ∀ i, t i ∉ turnSetList f b d) :
    Tendsto (fun n => (horizon ha (S n) (hn n)).panel
      (fun i => Sum.elim (panelSites f b d) t i * L n)) atTop
      (𝓝 (labels (Sum.elim (id : Fin ((marks f b d).1+1) → _)
        (fun i => probeIndex (turnSetList f b d) (t i))))) := by
  let p := Sum.elim (panelSites f b d) t
  have ht' : ∀ i, p i ∈ Icc b d := by
    rintro (i|i)
    · exact (numbered_partition hd hA).inside i
    · exact Ioo_subset_Icc_self (ht i)
  have hz' : ∀ i, p i ∉ turnSetList f b d := by
    rintro (i|i)
    · exact panel_off hd hA i
    · exact hz i
  have he : (fun i => probeIndex (turnSetList f b d) (p i)) =
      Sum.elim (id : Fin ((marks f b d).1+1) → _)
        (fun i => probeIndex (turnSetList f b d) (t i)) := by
    funext i
    cases i with
    | inl j => exact panel_index hA j
    | inr j => rfl
  have hu := fixed_probes ha hn h hf hN hA p ht' hz'
  rwa [he] at hu

assert_kernel_only both_probes
end TetraStereo.Engine.RingSaddle.Vary.Anchor
