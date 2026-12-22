import TetraStereo.Engine.RingRotorSplitRetroInstant

/-! # Fixed-time success events and their normalized stopping times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Wiener Mirror Response.Clock
variable {u k : ℝ} {ω : Ω} {f : ℝ → ℝ} {w : ℕ → Ω} {ℓ : ℕ → ℝ}

def countAt (L v u : ℝ) := ⌊u*Response.Clock.rate L v⌋₊

def share (X : ℕ → Ω → ℝ) (a L v u : ℝ) (ω : Ω) :=
  score X a L (countAt L v u) ω / target X a L ω

def bit (u x : ℝ) : ℝ := if x < u then 1 else 0

theorem bit_mem (u x : ℝ) : bit u x ∈ Icc (0:ℝ) 1 := by
  unfold bit
  split <;> simp

theorem bit_meas (u : ℝ) : Measurable (bit u) :=
  Measurable.ite (measurableSet_lt measurable_id' measurable_const) measurable_const measurable_const

theorem share_meas (hm : ∀ i, Measurable (X i)) (a L v u : ℝ) : Measurable (share X a L v u) := by
  have hs (n : ℕ) : Measurable (score X a L n) := score_meas (fun i _ => hm i) _ _
  exact (hs _).div (show Measurable (target X a L) from Measurable.iSup hs)

omit [MeasurableSpace Ω] in
theorem share_mem (X : ℕ → Ω → ℝ) (ha : 0 ≤ a) (ha' : a < 1) (L v u : ℝ) (ω : Ω) :
    share X a L v u ω ∈ Icc (0:ℝ) 1 := by
  have hr : ∀ i, 0 < listRatio X ω i := fun _ => exp_pos _
  have ht := exp_pos (-(2*L))
  have hp := total_pos ha ha' ht hr
  exact ⟨div_nonneg (nonneg ha ht (initial_pos hr _)) hp.le,
    (div_le_one hp).mpr (partial_le ha ha' ht hr _)⟩

omit [MeasurableSpace Ω] in
theorem index_iff {V : ℝ → Ω → ℕ} (hv : 0 < v) (hL : 0 < L) (hu : 0 ≤ u) :
    V L ω ≤ countAt L v u ↔ normalizedTime v V L ω ≤ u := by
  rw [countAt,Nat.le_floor_iff (show 0 ≤ u*Response.Clock.rate L v by unfold Response.Clock.rate; positivity),
    normalizedTime,Response.Clock.rate,←mul_div_assoc,le_div_iff₀ hv,div_le_iff₀ (by positivity),mul_comm]

omit [MeasurableSpace Ω] in
theorem share_iff (ha : 0 ≤ a) (ha' : a < 1) (hb' : β < 1)
    (hv : 0 < v) (hL : 0 < L) (hu : 0 ≤ u) :
    β ≤ share X a L v u ω ↔ normalizedTime v (hindsight X a β) L ω ≤ u := by
  have hr : ∀ i, 0 < listRatio X ω i := fun _ => exp_pos _
  have ht := exp_pos (-(2*L))
  rw [←index_iff hv hL hu,share,target,le_div_iff₀ (total_pos ha ha' ht hr)]
  obtain ⟨hp,hq⟩ := retrospect X L ha ha' hb' ω
  exact ⟨hq _,fun h => hp.trans (increasing ha ht hr h)⟩

omit [MeasurableSpace Ω] in
theorem share_zero (ha : 0 ≤ a) (ha' : a < 1) (hu : 0 ≤ u)
    (hf : Extrema.Path f) (hw : ∀ i j, |X j (w i)| ≤ K)
    (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (ht : u < peak f) :
    Tendsto (fun i => share X a (ℓ i) v u (w i)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun i =>
    hx.trans_le (share_mem X ha ha' _ _ _ _).1,?_⟩
  intro x hx
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min one_pos hx)
  obtain ⟨hb',hbx⟩ := lt_min_iff.mp hb'
  filter_upwards [hindsight_lower ha ha' hb hb' hf hw h ht] with i hi
  exact lt_trans (lt_of_not_ge fun e => hi.not_ge
    ((share_iff ha ha' hb' h.pos (h.scale i) hu).mp e)) hbx

assert_kernel_only share_iff
assert_kernel_only share_zero

end TetraStereo.Engine.RingSaddle.Depth
