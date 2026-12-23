import TetraStereo.Engine.RingRotorSplitMatrixProbeIndex
import TetraStereo.Engine.RingRotorSplitMatrixProbeQuiet
import TetraStereo.Engine.RingRotorSplitCaptureWide

/-! # A switch between two fixed probes separates their limiting normal labels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral Response.Clock Profile.Block Wiener

variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d x y : ℝ}

theorem probe_ordered (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
    (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (hA : strictOn f b d)
    (hx : x ∈ Icc b d) (hy : y ∈ Icc b d)
    (hx' : x ∉ turnSetList f b d) (hy' : y ∉ turnSetList f b d) (hlt : x < y) :
    Tendsto (fun n => (horizon ha (S n) (hn n)).corr (x*L n) (y*L n)) atTop
      (𝓝 (if probeIndex (turnSetList f b d) x = probeIndex (turnSetList f b d) y then 1 else 0)) := by
  obtain ⟨A,he,hz,hq⟩ := hA
  have hh : turnSetList f b d = A := by simp [turnSetList,← he]
  rw [hh] at hx' hy' ⊢
  let E := fun n => actual ha (S n) (hn n)
  have hi : ∀ᶠ n in atTop, (E n).K = tail ha (S n) 0 (N n) :=
    Eventually.of_forall fun _ => rfl
  have hu (n : ℕ) : (horizon ha (S n) (hn n)).corr (x*L n) (y*L n) =
      (E n).covariance (x*L n) (y*L n) := by
    simp only [Horizon.corr,Horizon.height,horizon_info]
    rfl
  simp_rw [hu]
  split
  next hl =>
    have ho := (probe_eq hx' hlt.le).mp hl
    refine quiet_correlation E ha h hf hN hi hlt fun z hz' => ?_
    refine hq z ⟨hx.1.trans hz'.1,hz'.2.trans hy.2⟩ fun hmem => ?_
    exact ho z hmem ⟨hz'.1.lt_of_ne (by rintro rfl; exact hx' hmem),
      hz'.2.lt_of_ne (by rintro rfl; exact hy' hmem)⟩
  next hl =>
    rw [probe_eq hx' hlt.le] at hl
    push Not at hl
    obtain ⟨z,hm,hu⟩ := hl
    exact (hz z hm).2.decorrelate E ha h hf hN hi hu

assert_kernel_only probe_ordered
end TetraStereo.Engine.RingSaddle.Vary.Anchor
