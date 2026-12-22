import TetraStereo.Engine.RingRotorSplitRetroDeficit
import TetraStereo.Engine.RingRotorSplitResponseDelay

/-! # The fixed-time calibration covers a larger range after first completion -/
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

def NoDelay (f : ℝ → ℝ) :=
  ∀ δ > 0, ∃ d > 1, Extrema.hit f d < Extrema.hit f 1 + δ

theorem index_large (h : Tracks f S ℓ v) (ht : 0 ≤ T) (hu : T < u) :
    ∀ᶠ n in atTop, lengthAt (ℓ n) v T ≤ countAt (ℓ n) v u := by
  have hr : Tendsto (fun n => rate (ℓ n) v) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h.large).atTop_div_const h.pos
  filter_upwards [(hr.const_mul_atTop (sub_pos.mpr hu)).eventually
    (eventually_ge_atTop 1)] with n hn
  apply Nat.le_floor
  unfold lengthAt
  push_cast
  linarith only [hn,Nat.floor_le (mul_nonneg ht (h.speed n).le)]

omit [MeasurableSpace Ω] in
theorem range_later (hf : Extrema.Path f) (hd : NoDelay f) (ht : Extrema.hit f 1 < u)
    (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (d : ℝ) :
    ∀ᶠ i in atTop, ℓ i+d ≤ span X (countAt (ℓ i) v u) (w i) := by
  obtain ⟨q,hq,hh⟩ := hd _ (sub_pos.mpr ht)
  let r := (q-1)/3
  have hr : 0 < r := by unfold r; linarith
  filter_upwards [h.span hf hr q,index_large h (hf.hit_nonneg q) (by linarith : Extrema.hit f q < u),
      (h.large.const_mul_atTop hr).eventually (eventually_ge_atTop d)] with i hs hi he
  obtain ⟨j,hj,hj'⟩ := hs.top
  obtain ⟨k,hk,hk'⟩ := hs.bot
  have hm := (inside (X := X) (w i) (Nat.succ_le_of_lt hj |>.trans hi)).2
  have hn := (inside (X := X) (w i) (Nat.succ_le_of_lt hk |>.trans hi)).1
  have hq' : q = 1+3*r := by unfold r; ring
  have hx := congrArg (fun y => y*ℓ i) ((hf.range_eq (one_pos.trans hq).le).trans hq')
  unfold span
  linarith only [hm,hn,hj',hk',he,hx]

omit [MeasurableSpace Ω] in
theorem cert_bounds (ha : 0 ≤ a) (ha' : a < 1)
    (X : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ fraction X a L n ω ∧ fraction X a L n ω ≤ score X a L n ω / target X a L ω ∧
    score X a L n ω / target X a L ω ≤ 1 := by
  have hr : ∀ i, 0 < listRatio X ω i := fun _ => exp_pos _
  have ht := exp_pos (-(2*L))
  have hp := Mirror.total_pos ha ha' ht hr
  exact ⟨div_nonneg (Mirror.nonneg ha ht (Mirror.initial_pos hr _))
    (hp.le.trans (Mirror.upper_bound ha ha' ht hr _)),
    (Mirror.every_continuation ha ha' ht hr hr (n := n) rfl).2.2,
    (div_le_one hp).mpr (Mirror.partial_le ha ha' ht hr _)⟩

omit [MeasurableSpace Ω] in
theorem cert_later (ha : 0 ≤ a) (ha' : a < 1)
    (hf : Extrema.Path f) (hd : NoDelay f) (ht : Extrema.hit f 1 < u)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (d : ℝ) :
    Tendsto (fun i => fraction X a (ℓ i+d) (countAt (ℓ i) v u) (w i)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun b hb => Eventually.of_forall fun i =>
    (cert_bounds ha ha' X (ℓ i+d) (countAt (ℓ i) v u) (w i)).2.1.trans_lt
      ((cert_bounds ha ha' _ _ _ _).2.2.trans_lt hb)⟩
  intro b hb
  obtain ⟨β,hb,hb'⟩ := exists_between (max_lt one_pos hb)
  obtain ⟨D,_,he⟩ := by_range (Ω := Ω) ha ha' (max_lt_iff.mp hb).1 hb' K
  filter_upwards [(tendsto_atTop_add_const_right _ d h.large).eventually he,
    range_later hf hd ht h (d+D)] with i hi hh
  exact lt_of_lt_of_le (max_lt_iff.mp hb).2 (hi X (w i) (hw i) _ (by linarith))

omit [MeasurableSpace Ω] in
theorem share_later (ha : 0 ≤ a) (ha' : a < 1)
    (hf : Extrema.Path f) (hd : NoDelay f) (ht : Extrema.hit f 1 < u)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (d : ℝ) :
    Tendsto (fun i => score X a (ℓ i+d) (countAt (ℓ i) v u) (w i) /
      target X a (ℓ i+d) (w i)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (cert_later ha ha' hf hd ht hw h d) tendsto_const_nhds
    (fun _ => (cert_bounds ha ha' _ _ _ _).2.1) (fun _ => (cert_bounds ha ha' _ _ _ _).2.2)

omit [MeasurableSpace Ω] in
theorem cert_earlier (ha : 0 ≤ a) (ha' : a < 1) (hu : 0 ≤ u)
    (hf : Extrema.Path f) (hw : ∀ i j, |X j (w i)| ≤ K)
    (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (ht : u < Extrema.hit f 1) :
    Tendsto (fun i => fraction X a (ℓ i) (countAt (ℓ i) v u) (w i)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun i =>
    hx.trans_le (cert_bounds ha ha' X _ _ _).1,?_⟩
  intro x hx
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min one_pos hx)
  obtain ⟨hb',hbx⟩ := lt_min_iff.mp hb'
  filter_upwards [stopping_pair_lower ha ha' hb hb' hf hw h
    (sub_lt_self _ zero_lt_one) ht] with i hi
  refine lt_trans (lt_of_not_ge fun e => hi.2.not_ge ?_) hbx
  exact (index_iff h.pos (h.scale i) hu).mp ((cert_stop X _ ha ha' hb' _).2 _ e)

assert_kernel_only share_later
assert_kernel_only cert_earlier

end TetraStereo.Engine.RingSaddle.Depth
