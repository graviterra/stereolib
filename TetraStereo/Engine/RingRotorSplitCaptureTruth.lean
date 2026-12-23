import TetraStereo.Engine.RingRotorSplitCaptureCertificate

/-! # The observable certificate rules out every unreported crossing -/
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

open Launch (Bath)
variable {M : Option ℕ} {p : Packet} {x : ℝ} {X : ℕ → ℝ}
theorem valid.probes (H : valid b d a) {x : ℝ} (hx : 0 < x) :
    ScoreCurve.Probes (b*x) (d*x) (leftProbes a x) (rightProbes a x) := by
  have hh (i j : Fin k) (hij : i < j) : rightProbes a x i ≤ leftProbes a x j :=
    mul_le_mul_of_nonneg_right ((Fin.strictMono_iff_lt_succ.mpr H.2).monotone (show i.succ ≤ j.castSucc from hij)) hx.le
  refine ⟨fun i => mul_lt_mul_of_pos_right ((Fin.strictMono_iff_lt_succ.mpr H.2) (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) hx,?_,?_⟩
  · intro i
    exact Ioo_subset_Ioo (mul_le_mul_of_nonneg_right (H.1 i.castSucc).1 hx.le)
      (mul_le_mul_of_nonneg_right (H.1 i.succ).2 hx.le)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hy hz
    rcases lt_or_gt_of_ne hij with hl|hl
    · exact (not_lt.mpr (hh i j hl)) (hz.1.trans hy.2)
    · exact (not_lt.mpr (hh j i hl)) (hy.1.trans hz.2)


theorem certify (hm : covers 1 M) (hx : 0 < x) (ω : Bath)
    (hg : ¬ incomplete b d x p (actualPath ha X hm ω)) :
    (actual ha X hm).covered (b*x) (d*x)
      (leftProbes (dividersOf p.1 b d p) x) (rightProbes (dividersOf p.1 b d p) x) ω := by
  have h : accounts p.1 b d x p (actualPath ha X hm ω) := not_not.mp hg
  exact ((actual ha X hm).detect (h.1.probes hx) ω).2 (not_lt.mpr h.2)

def missedMass (ha : 0 < α) (hm : covers 1 M) (b d x : ℝ) (X : ℕ → ℝ) (p : Packet) :=
  (source M).real {ω | incomplete b d x p (actualPath ha X hm ω)}

theorem tracked_cover (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) :
    Tendsto (fun n => missedMass ha (hn n) b d (L n) (S n)
      (packet (response ha S N n) (L n) b d)) atTop (𝓝 0) := by
  let P n := packet (response ha S N n) (L n) b d
  have hp : Tendsto P atTop (𝓝 (marks f b d)) := (hs.transfer ha h hf hN hd.le).2
  have he : ∀ᶠ n in atTop, (P n).1 = (marks f b d).1 :=
    hp.fst_nhds.eventually ((isOpen_discrete {(marks f b d).1}).mem_nhds (mem_singleton _))
  have hv := packet_dividers ha h hf hN hd hs
  have hw := divider_partition hd hs hv
  have ht := moving_capture ha hn h hf hN hd hs hv (hw.mono fun _ hh => hh.inside)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [he,hw] with n he' hw'
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hb hg
  apply hb
  change accounts (P n).1 b d (L n) (P n) _
  rw [he']
  exact ⟨⟨hw'.inside, Fin.strictMono_iff_lt_succ.mp hw'.mono⟩,
    (count_covered ha (S n) (hn n) hw' (h.scale n) hg).le⟩

assert_kernel_only certify
assert_kernel_only tracked_cover
end TetraStereo.Engine.RingSaddle.Vary.Anchor
