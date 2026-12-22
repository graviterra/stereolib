import TetraStereo.Engine.RingRotorSplitRetroPeak
import TetraStereo.Engine.RingRotorSplitExtremaLast

/-! # The two orientation peaks give simultaneous lower bounds on retrospective and online times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Response.Clock
variable {f : ℝ → ℝ} {t u : ℝ} {w : ℕ → Ω} {ℓ : ℕ → ℝ}

omit [MeasurableSpace Ω] in
theorem neg_pos_walk (j : ℕ) (ω : Ω) :
    pos (-X) j ω = -pos X j ω := by
  induction j with
  | zero => rw [pos_zero,pos_zero,neg_zero]
  | succ j ih => rw [pos_step,pos_step,ih,Pi.neg_apply,Pi.neg_apply]; ring

omit [MeasurableSpace Ω] in
theorem reverse_tracks (h : Tracks f (fun i j => pos X j (w i)) ℓ v) :
    Tracks (-f) (fun i j => pos (-X) j (w i)) ℓ v := by
  refine ⟨h.pos,h.large,h.scale,fun i => pos_zero _,?_⟩
  intro T ht ε he
  filter_upwards [h.grid T ht ε he] with i hi j hj
  rw [neg_pos_walk,neg_div,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact hi j hj

theorem peak_or_trough (hf : Extrema.Path f) :
    peak f = Extrema.hit f 1 ∨ peak (-f) = Extrema.hit f 1 := by
  rcases hf.extreme zero_le_one with hh|hh
  · left
    rw [peak,←hh]
    exact hf.time_endpoint zero_lt_one
  · right
    have he := hf.neg.time_endpoint zero_lt_one
    rw [Extrema.hit_neg,Pi.neg_apply,hh,Extrema.low,neg_neg] at he
    exact he

omit [MeasurableSpace Ω] in
theorem normalized_le {Y Z : ℝ → Ω → ℕ} {ω : Ω}
    (hv : 0 < v) (h : Y L ω ≤ Z L ω) :
    normalizedTime v Y L ω ≤ normalizedTime v Z L ω :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hv.le) (sq_nonneg L)

omit [MeasurableSpace Ω] in
theorem stopping_pair_lower (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1)
    (hf : Extrema.Path f) (hw : ∀ i j, |X j (w i)| ≤ K)
    (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (ht : t < peak f) (hu : u < Extrema.hit f 1) :
    ∀ᶠ i in atTop, t < (normalizedPair X a β v (ℓ i) (w i)).1 ∧
      u < (normalizedPair X a β v (ℓ i) (w i)).2 := by
  refine (hindsight_lower ha ha' hb hb' hf hw h ht).and ?_
  rcases peak_or_trough hf with he|he
  · rw [←he] at hu
    filter_upwards [hindsight_lower ha ha' hb hb' hf hw h hu] with i hi
    exact hi.trans_le (normalized_le h.pos (retro_le X (ℓ i) ha ha' hb' (w i)))
  · rw [←he] at hu
    have hw' : ∀ i j, |(-X) j (w i)| ≤ K := by simpa only [Pi.neg_apply,abs_neg] using hw
    obtain ⟨hd,hd'⟩ := discount_mem ha ha' hb hb' K
    filter_upwards [hindsight_lower ha ha' hd (hd'.trans hb') hf.neg hw' (reverse_tracks h) hu]
      with i hi
    exact hi.trans_le (normalized_le h.pos (reverse_le ha ha' hb hb' (h.scale i) (hw i)))

assert_kernel_only stopping_pair_lower

end TetraStereo.Engine.RingSaddle.Depth
