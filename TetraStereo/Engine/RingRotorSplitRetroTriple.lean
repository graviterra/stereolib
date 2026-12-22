import TetraStereo.Engine.RingRotorSplitRetroGainLate

/-! # Path comparison for the fixed-time triple of retention, certification and gain -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Response.Clock
variable {u k : ℝ} {ω : Ω} {f : ℝ → ℝ} {w : ℕ → Ω} {ℓ : ℕ → ℝ}
variable {S : ℕ → ℕ → ℝ} {T p q d : ℝ}

def triple (X : ℕ → Ω → ℝ) (a L v u k : ℝ) (ω : Ω) :=
  (share X a L v u ω,fraction X a L (countAt L v u) ω,gainAt X a L v u k ω)

def tripleLimit (f : ℝ → ℝ) (u k : ℝ) :=
  (bit u (peak f),bit u (Extrema.hit f 1),
    1+(k^2-1)*Extrema.mark f 1*bit u (Extrema.hit f 1))

theorem Online.triple_meas (H : Online μ ℱ X K v) (a L u k : ℝ) :
    Measurable (triple X a L v u k) :=
  (share_meas H.measurable _ _ _ _).prodMk
    (((H.fraction_seen _ _ _).mono (ℱ.le _) le_rfl).prodMk
      ((score_meas (fun i _ => H.measurable i) _ _).div (score_meas (fun i _ => H.measurable i) _ _)))

theorem limit_meas [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {ℋ : Filtration ℝ m}
    (P : Wiener.Process μ ℋ B) (u k : ℝ) :
    AEMeasurable (fun ω => tripleLimit (Wiener.track B ω) u k) μ := by
  have hm := (bit_meas u).comp (P.time_meas 1)
  have hg : Measurable (fun ω =>
      1+(k^2-1)*Extrema.mark (Wiener.track B ω) 1*bit u (Wiener.time B 1 ω)) :=
    measurable_const.add ((measurable_const.mul (P.mark_meas 1)).mul hm)
  exact ((bit_meas u).comp_aemeasurable P.maximum_duration.1.aemeasurable).prodMk
    (hm.prodMk hg).aemeasurable

omit [MeasurableSpace Ω] in
theorem tail_pair (ha : 0 ≤ a) (ha' : a < 1) (hf : Extrema.Path f)
    (hd : NoDelay f) (hp : 0 < Extrema.high f 1)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v)
    (hu : 0 < u) (ht : Extrema.hit f 1 ≠ u) (hk : 0 < k) :
    Tendsto (fun i => (triple X a (ℓ i) v u k (w i)).2)
      atTop (𝓝 (tripleLimit f u k).2) := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · have hc := cert_later ha ha' hf hd ht hw h 0
    simp only [add_zero] at hc
    simp only [tripleLimit,bit,if_pos ht,mul_one]
    exact hc.prodMk_nhds (gain_later ha ha' hf hd hp hw h ht hk)
  · simp only [tripleLimit,bit,if_neg ht.not_gt,mul_zero,add_zero]
    exact (cert_earlier ha ha' hu.le hf hw h ht).prodMk_nhds (gain_early ha hu hf ht hw h k)

omit [MeasurableSpace Ω] in
theorem triple_compare (ha : 0 ≤ a) (ha' : a < 1) (hf : Extrema.Path f)
    (hd : NoDelay f) (hp : 0 < Extrema.high f 1)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v)
    (hu : 0 < u) (ht : Extrema.hit f 1 ≠ u) (he : peak f ≠ u) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, dist (triple X a (ℓ i) v u k (w i)) (tripleLimit f u k) ≤
      1-share X a (ℓ i) v u (w i) - (1-bit u (peak f)) + ε := by
  have hs := Metric.tendsto_nhds.mp
    (tail_pair ha ha' hf hd hp hw h hu ht hk) _ (half_pos hε)
  rcases lt_or_gt_of_ne he with he|he
  · filter_upwards [hs] with i hi
    have hy := (share_mem X ha ha' (ℓ i) v u (w i)).2
    rw [Prod.dist_eq,max_le_iff]
    have hb : bit u (peak f) = 1 := if_pos he
    rw [hb]
    constructor
    · change dist (share X a (ℓ i) v u (w i)) (bit u (peak f)) ≤ _
      rw [hb,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy)]
      linarith
    · exact hi.le.trans (by linarith)
  · have hx := (share_zero ha ha' hu.le hf hw h he).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hs,hx] with i hi hx
    have hy := (share_mem X ha ha' (ℓ i) v u (w i)).1
    rw [Prod.dist_eq,max_le_iff]
    have hb : bit u (peak f) = 0 := if_neg he.not_gt
    rw [hb]
    constructor
    · change dist (share X a (ℓ i) v u (w i)) (bit u (peak f)) ≤ _
      rw [hb,Real.dist_eq,sub_zero,abs_of_nonneg hy]
      linarith
    · exact hi.le.trans (by linarith)

assert_kernel_only limit_meas
assert_kernel_only triple_compare

end TetraStereo.Engine.RingSaddle.Depth
