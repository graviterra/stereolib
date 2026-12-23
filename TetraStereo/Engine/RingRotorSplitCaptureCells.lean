import TetraStereo.Engine.RingRotorSplitCapturePanel

/-! # Adjacent probes recover every zero simultaneously with high probability -/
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

def leftProbes (a : Fin (k+1) → ℝ) (x : ℝ) (i : Fin k) := a i.castSucc * x
def rightProbes (a : Fin (k+1) → ℝ) (x : ℝ) (i : Fin k) := a i.succ * x

structure Partition (f : ℝ → ℝ) (b d : ℝ) (a : Fin (k+1) → ℝ) : Prop where
  mono : StrictMono a
  inside : ∀ i, a i ∈ Icc b d
  split : SplitBy f a
  size : (marks f b d).1 = k

theorem Partition.probes (H : Partition f b d a) {x : ℝ} (hx : 0 < x) :
    ScoreCurve.Probes (b*x) (d*x) (leftProbes a x) (rightProbes a x) := by
  have hh (i j : Fin k) (hij : i < j) : rightProbes a x i ≤ leftProbes a x j :=
    mul_le_mul_of_nonneg_right (H.mono.monotone (show i.succ ≤ j.castSucc from hij)) hx.le
  refine ⟨fun i => mul_lt_mul_of_pos_right (H.mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) hx,?_,?_⟩
  · intro i
    exact Ioo_subset_Ioo (mul_le_mul_of_nonneg_right (H.inside i.castSucc).1 hx.le)
      (mul_le_mul_of_nonneg_right (H.inside i.succ).2 hx.le)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hy hz
    rcases lt_or_gt_of_ne hij with hl|hl
    · exact (not_lt.mpr (hh i j hl)) (hz.1.trans hy.2)
    · exact (not_lt.mpr (hh j i hl)) (hy.1.trans hz.2)

theorem Partition.capture (H : Partition f b d a) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (hd : b < d) (hs : strictOn f b d) :
    Tendsto (fun n => (source (N n)).real {ω | ¬ (actual ha (S n) (hn n)).covered
      (b*L n) (d*L n) (leftProbes a (L n)) (rightProbes a (L n)) ω}) atTop (𝓝 0) := by
  refine ScoreCurve.capture (fun n => actual ha (S n) (hn n)) _ _ _ _
    (Eventually.of_forall fun n => ⟨mul_lt_mul_of_pos_right hd (h.scale n),H.probes (h.scale n)⟩)
    ?_ (fun i => split_pair ha hn H.split H.mono h hf hN (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  have ht := hs.angular_limit ha h hf hN hd.le
  rw [H.size] at ht
  rw [Fintype.card_fin]
  exact ht
assert_kernel_only Partition.capture
end TetraStereo.Engine.RingSaddle.Vary.Anchor
