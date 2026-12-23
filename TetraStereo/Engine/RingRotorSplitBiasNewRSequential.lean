import TetraStereo.Engine.RingRotorSplitBiasNewRShift

/-! # Joint compact-open path and retained-position convergence along every accurate sequence -/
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

open TopologicalSpace
local instance posMeasRSequential : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelRSequential : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {R : ℕ → Fin k → ℝ} {A : ℕ → Fin (k+1) → ℝ} {z : Fin k → ℝ}
    {w : ℕ → Bath} {y : Fin (k+1) → ℝ}

theorem sequential_display (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    (hd : Partition f b d a) (hw : ∀ i, z i ∈ Ioo (a i.castSucc) (a i.succ))
    (hR : ∀ i, Tendsto (fun n => R n i/L n) atTop (𝓝 (z i)))
    (hA : Tendsto A atTop (𝓝 a)) (hP : ∀ᶠ n in atTop, Partition f b d (A n))
    (hy : ∀ j, y j ≠ 0)
    (ht : Tendsto (fun n => signPanel ha (S n) (N n) a (L n) (w n)) atTop (𝓝 y))
    (hg : ∀ n, w n ∈ accurate (actual ha (S n) (hn n)) b d a (L n) (R n) (width n))
    (hc : ∀ n, (actual ha (S n) (hn n)).covered (b*L n) (d*L n)
      (leftProbes (A n) (L n)) (rightProbes (A n) (L n)) (w n)) :
    Tendsto (fun n => displayed (A n) (L n) (R n) (actualPath ha (S n) (hn n) (w n)))
      atTop (𝓝 (limiting y)) := by
  let g n := actualPath ha (S n) (hn n) (w n)
  let x n := signPanel ha (S n) (N n) a (L n) (w n)
  have hx (j) : Tendsto (fun n => x n j) atTop (𝓝 (y j)) := tendsto_pi_nhds.mp ht j
  have hl (i : Fin k) := hx i.castSucc
  have hr (i : Fin k) := hx i.succ
  have he : Tendsto (fun n => displayed a (L n) (R n) (g n)) atTop (𝓝 (limiting y)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hf : Tendsto (fun n => translated (g n) (R n i)) atTop
        (𝓝 (modelPath (y i.castSucc) (y i.succ))) :=
      compact_rotation hL (hR i) (hw i).1 (hw i).2 (hl i) (hr i)
        (fun n => (hg n).2 i)
    have hm := marked_limit
      (P := fun n => firstZero (leftProbes a (L n) i) (rightProbes a (L n) i) (g n) - R n i)
      (hl i) (hr i) (hy _) (hy _) (fun n => measured_offset ha (hd.probes (hp n)) (hg n).1 i)
    exact hf.prodMk_nhds hm
  have hloc : ∀ᶠ n in atTop, ∀ i : Fin k, ∀ t : ℝ, |t-R n i-Real.log
      (|x n i.castSucc / x n i.succ|)| < width n →
      t ∈ Ioo (leftProbes (A n) (L n) i) (rightProbes (A n) (L n) i) := by
    refine eventually_all.mpr fun i => ?_
    exact location hL hp (hR i) (ratio_limit (hl i) (hr i) (hy _) (hy _))
      (tendsto_pi_nhds.mp hA _) (tendsto_pi_nhds.mp hA _) (hw i).1 (hw i).2
  refine he.congr' ?_
  filter_upwards [hP,hloc] with n hi hj
  exact shift_display ha (hd.probes (hp n)) (hi.probes (hp n)) (hg n).1 (hc n) hj

assert_kernel_only sequential_display
end TetraStereo.Engine.RingSaddle.Vary.Anchor
