import TetraStereo.Engine.RingRotorSplitRetroGainEarly

/-! # Removing the mirror offset when the limiting maximum is positive -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Response Response.Clock
variable {u k : ℝ} {ω : Ω} {f : ℝ → ℝ} {w : ℕ → Ω} {ℓ : ℕ → ℝ}
variable {S : ℕ → ℕ → ℝ} {T p q d : ℝ}

theorem reference_grows (h : Tracks f S ℓ v) (hf : Extrema.Path f) (ha : 0 ≤ a)
    (hp : 0 < Extrema.high f 1) :
    Tendsto (fullRef a S ℓ) atTop atTop := by
  have he := (h.pointwise hf ha (long_full ℓ v) zero_lt_one).pos_mul_atTop hp h.large
  have hg := tendsto_exp_atTop.comp (he.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  apply hg.congr'
  filter_upwards with i
  have hr : 0 < fullRef a S ℓ i := positive ha (h.start i) (N := none) trivial (exp_pos _)
  simp only [Function.comp_apply,height,one_mul,div_mul_cancel₀ _ (h.scale i).ne',
    mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
  exact exp_log hr

omit [MeasurableSpace Ω] in
theorem target_positive (ha : 0 ≤ a) (ha' : a < 1) (X : ℕ → Ω → ℝ) (L : ℝ) (ω : Ω) :
    0 < target X a L ω := Mirror.total_pos ha ha' (exp_pos _) (fun _ => exp_pos _)

omit [MeasurableSpace Ω] in
theorem target_grows (ha : 0 ≤ a) (ha' : a < 1) (hf : Extrema.Path f)
    (hd : NoDelay f) (hp : 0 < Extrema.high f 1)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (d : ℝ) :
    Tendsto (fun i => target X a (ℓ i+d) (w i)) atTop atTop := by
  have hc := zero_lt_one.trans_le (cap_ge ha K)
  have ht := gain_ref h hf hd ha (div_pos (exp_pos (2*d)) hc)
  have hm : 0 < 1+(exp (2*d)/cap a K-1)*Extrema.mark f 1 := by
    rcases Extrema.mark_cases f 1 with e|e
    · simp [e]
    rw [e,mul_one,add_sub_cancel]
    positivity
  refine tendsto_atTop_mono' _ ?_ (ht.pos_mul_atTop hm (reference_grows h hf ha hp))
  filter_upwards with i
  have hr : 0 < fullRef a (fun n j => pos X j (w n)) ℓ i :=
    positive ha (h.start i) (N := none) trivial (exp_pos _)
  rw [div_mul_cancel₀ _ hr.ne']
  exact (compare_target ha ha' (hw i) _ _).1

theorem offset_stable {x y : ℕ → ℝ} (h : Tendsto (fun i => x i/y i) atTop (𝓝 1))
    (hy : ∀ i, 0 < y i) (hd : 0 < d) :
    Tendsto (fun i => (x i+d)/(y i+d)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with i hi
  rw [Real.dist_eq,div_sub_one (add_pos (hy i) hd).ne',add_sub_add_right_eq_sub,abs_div,
      abs_of_pos (add_pos (hy i) hd)]
  rw [Real.dist_eq,div_sub_one (hy i).ne',abs_div,abs_of_pos (hy i)] at hi
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (abs_nonneg _) (hy i)
    (le_add_of_nonneg_right hd.le)) hi

theorem remove_offset {x y : ℕ → ℝ}
    (h : Tendsto (fun i => (x i+d)/(y i+d)) atTop (𝓝 p))
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (hd : 0 < d) :
    Tendsto (fun i => x i/y i) atTop (𝓝 p) := by
  have hh {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) :
      Tendsto (fun i => (z i+d)/z i) atTop (𝓝 1) := by
    have hu := ((tendsto_const_nhds (x := d)).div_atTop hz).const_add 1
    rw [add_zero] at hu
    apply hu.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
    rw [add_div,div_self hi.ne']
  have ht := (h.mul (hh hy)).div (hh hx) one_ne_zero
  rw [mul_one,div_one] at ht
  apply ht.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0),hy.eventually (eventually_gt_atTop 0)]
    with i hi hj
  simp only [Pi.div_apply]
  field_simp

assert_kernel_only target_grows
assert_kernel_only offset_stable
assert_kernel_only remove_offset

end TetraStereo.Engine.RingSaddle.Depth
