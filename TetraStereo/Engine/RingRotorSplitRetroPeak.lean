import TetraStereo.Engine.RingRotorSplitRetroReverse
import TetraStereo.Engine.RingRotorSplitResponseTopology

/-! # Lower semicontinuity of the first successful prefix at a locally uniform path limit -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Response.Clock
variable {f : ℝ → ℝ} {t T : ℝ} {w : ℕ → Ω} {ℓ : ℕ → ℝ}

def peak (f : ℝ → ℝ) := Extrema.firstTime f (Extrema.high f 1)

theorem peak_window (hf : Extrema.Path f) :
    peak f ∈ Icc 0 (Extrema.hit f 1) := by
  obtain ⟨u,hu,he⟩ := hf.high_attained 1
  have hm : u ∈ {s | 0 ≤ s ∧ f s = Extrema.high f 1} := ⟨hu.1,he⟩
  exact ⟨le_csInf ⟨_,hm⟩ (fun _ h => h.1),
    (csInf_le ⟨0,fun _ h => h.1⟩ hm).trans hu.2⟩

theorem peak_gap (hf : Extrema.Path f) (ht : 0 ≤ t) (ht' : t < peak f) :
    ∃ d > 0, ∀ u ∈ Icc 0 t, f u + 3*d ≤ Extrema.high f 1 := by
  obtain ⟨s,hs,he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hf.cont.continuousOn
  have hs' : f s < Extrema.high f 1 := by
    have hs' : s ≤ Extrema.hit f 1 := hs.2.trans (ht'.le.trans (peak_window hf).2)
    refine lt_of_le_of_ne (hf.le_high ⟨hs.1,hs'⟩) fun e => ht'.not_ge ?_
    exact (csInf_le (s := {u | 0 ≤ u ∧ f u = Extrema.high f 1})
      ⟨0,fun _ h => h.1⟩ ⟨hs.1,e⟩).trans hs.2
  refine ⟨(Extrema.high f 1-f s)/3,by linarith,fun u hu => ?_⟩
  linarith only [show f u ≤ f s from he hu]

theorem seen_on_horizon (ht : 0 ≤ T) (hv : 0 < v) :
    ∀ᶠ L in atTop, lengthAt L v T ≤ checkpoints L := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (T/v+1)] with L hl h
  have hp := zero_lt_one.trans_le hl
  have hh : (lengthAt L v T:ℝ) ≤ (checkpoints L:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil (L^3))
    unfold lengthAt rate
    push_cast
    refine le_trans (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ T*(L^2/v))) 1) ?_
    rw [← mul_div_assoc,mul_div_right_comm]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg L),one_le_pow₀ hl (n:=2)]
  exact_mod_cast hh

omit [MeasurableSpace Ω] in
theorem span_exit (hf : Extrema.Path f) {k N : ℕ} {ω : Ω}
    (hs : Span (fun i => pos X i ω) k (Extrema.high f 1*L) (Extrema.low f 1*L) (δ*L))
    (hk : k ≤ N) (hh : h ≤ Extrema.high f 1*L-δ*L) :
    h ≤ stopped X L h N ω := by
  obtain ⟨j,hj,he⟩ := hs.top
  obtain ⟨i,hi,ho,hp,hl⟩ := first (fun i => X i ω) L h N
  unfold stopped
  rw [ho]
  change h ≤ pos X i ω
  by_contra! hi'
  have hij : i < j+1 := by
    rcases lt_trichotomy i (j+1) with ht|ht|ht
    · exact ht
    · rw [ht] at hi'; exact (hi'.not_ge (hh.trans he)).elim
    · exact ((hp _ ht).2.not_ge (hh.trans he)).elim
  have hx := (hs.box i (by omega)).1
  apply hl.resolve_left (by omega)
  refine ⟨?_,hi'⟩
  change h-L ≤ pos X i ω
  linarith only [hx,hh,congrArg (fun y => y * L) (hf.range_eq zero_le_one)]

omit [MeasurableSpace Ω] in
theorem hindsight_lower (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1)
    (hf : Extrema.Path f) (hw : ∀ i j, |X j (w i)| ≤ K)
    (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (ht : t < peak f) :
    ∀ᶠ i in atTop, t < normalizedTime v (hindsight X a β) (ℓ i) (w i) := by
  have hv := h.pos
  rcases lt_or_ge t 0 with ht'|ht'
  · exact Eventually.of_forall fun i => ht'.trans_le (by unfold normalizedTime; positivity)
  obtain ⟨d,hd,hp⟩ := peak_gap hf ht' ht
  let T := Extrema.hit f 1
  filter_upwards [h.grid t ht' d hd,h.span hf hd 1,
    h.large.eventually (eventually_band ha ha' hb hb' hd K),
    h.large.eventually (seen_on_horizon (hf.hit_nonneg 1) hv)] with i hg hs hB hk
  by_contra! he
  let n := hindsight X a β (ℓ i) (w i)
  have hn : (n:ℝ) / rate (ℓ i) v ≤ t := by
    rw [rate,div_div_eq_mul_div,mul_comm (n:ℝ)]
    exact he
  have hL := h.scale i
  have hr := h.speed i
  have htT := ht.le.trans (peak_window hf).2
  have hn' : n ≤ checkpoints (ℓ i) :=
    (Nat.le_succ_of_le (Nat.le_floor ((div_le_iff₀ hr).mp (hn.trans htT)))).trans hk
  obtain ⟨j,hj,heq⟩ := hi_attained X n (w i)
  have hj' := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) hr.le).trans hn
  have hm := hp _ ⟨by positivity,hj'⟩
  have hu := (abs_lt.mp (hg j hj')).2
  have hl : high X n (w i) + d*ℓ i ≤ Extrema.high f 1*ℓ i-d*ℓ i := by
    rw [← heq]
    linarith only [(div_le_iff₀ hL).mp (show pos X j (w i) / ℓ i ≤ Extrema.high f 1-2*d
      by linarith only [hm,hu])]
  exact (lt_irrefl n) (upper_catches ha ha' hb hb' hL hB.noise hn' (hw i) hB.up
    (span_exit hf hs hk hl))

assert_kernel_only hindsight_lower

end TetraStereo.Engine.RingSaddle.Depth
