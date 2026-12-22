import TetraStereo.Engine.RingRotorSplitRetroShort

/-! # The calibrated prefix sees no gain before unit range -/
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

def gainAt (X : ℕ → Ω → ℝ) (a L v u k : ℝ) (ω : Ω) :=
  score X a (L+log k) (countAt L v u) ω / score X a L (countAt L v u) ω

theorem ratio_match {x y z : ℕ → ℝ}
    (hx : Tendsto (fun i => x i/z i) atTop (𝓝 1))
    (hy : Tendsto (fun i => y i/z i) atTop (𝓝 1)) :
    Tendsto (fun i => x i/y i) atTop (𝓝 1) := by
  have h := hx.div hy one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hy.eventually (lt_mem_nhds zero_lt_one)] with i hi
  exact div_div_div_cancel_right₀ (show z i ≠ 0 by intro e; simp [e] at hi) _ _

omit [MeasurableSpace Ω] in
theorem score_early (ha : 0 ≤ a) (hu : 0 < u)
    (hf : Extrema.Path f) (ht : u < Extrema.hit f 1)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (d : ℝ) :
    Tendsto (fun i => score X a (ℓ i+d) (countAt (ℓ i) v u) (w i) /
      W a (rows (fun j => pos X j (w i)) (countAt (ℓ i) v u))) atTop (𝓝 1) := by
  have hc := zero_lt_one.trans_le (cap_ge ha K)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (before_read h hf ha hu ht (div_pos (exp_pos (2*d)) hc))
    (before_read h hf ha hu ht (mul_pos (by norm_num : (0:ℝ) < 2) (exp_pos (2*d))))
    (fun i => div_le_div_of_nonneg_right (compare_score ha (hw i) _ _ _).1 (W_nonneg _ _))
    (fun i => div_le_div_of_nonneg_right (compare_score ha (hw i) _ _ _).2 (W_nonneg _ _))

omit [MeasurableSpace Ω] in
theorem gain_early (ha : 0 ≤ a) (hu : 0 < u)
    (hf : Extrema.Path f) (ht : u < Extrema.hit f 1)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (k : ℝ) :
    Tendsto (fun i => gainAt X a (ℓ i) v u k (w i)) atTop (𝓝 1) := by
  have hz := score_early ha hu hf ht hw h 0
  simp only [add_zero] at hz
  exact ratio_match (score_early ha hu hf ht hw h (log k)) hz

def fullRef (a : ℝ) (S : ℕ → ℕ → ℝ) (ℓ : ℕ → ℝ) (i : ℕ) :=
  read a (S i) none (exp (2*ℓ i))

theorem gain_ref (h : Tracks f S ℓ v) (hf : Extrema.Path f) (hd : NoDelay f) (ha : 0 ≤ a)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun i => read a (S i) none (b*exp (2*ℓ i)) / fullRef a S ℓ i)
      atTop (𝓝 (1+(b-1)*Extrema.mark f 1)) := by
  obtain ⟨p,q,hw⟩ := window_exists hf zero_lt_one hd
  simpa only [fullRef,base,one_mul] using h.gain hf ha zero_lt_one (long_full ℓ v) hw hb

omit [MeasurableSpace Ω] in
theorem inactive (ha : 0 ≤ a) (ha' : a < 1) (hf : Extrema.Path f)
    (hd : NoDelay f) (hm : Extrema.mark f 1 = 0)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v) (d : ℝ) :
    Tendsto (fun i => target X a (ℓ i+d) (w i) / fullRef a (fun i j => pos X j (w i)) ℓ i)
      atTop (𝓝 1) := by
  have hc := zero_lt_one.trans_le (cap_ge ha K)
  have ht := gain_ref h hf hd ha (div_pos (exp_pos (2*d)) hc)
  have hu := gain_ref h hf hd ha (mul_pos (by norm_num : (0:ℝ) < 2) (exp_pos (2*d)))
  simp only [hm,mul_zero,add_zero] at ht hu
  have hp (i : ℕ) : 0 < fullRef a (fun i j => pos X j (w i)) ℓ i :=
    positive ha (h.start i) (N := none) trivial (exp_pos _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht hu
    (fun i => div_le_div_of_nonneg_right (compare_target ha ha' (hw i) _ _).1 (hp i).le)
    (fun i => div_le_div_of_nonneg_right (compare_target ha ha' (hw i) _ _).2 (hp i).le)

assert_kernel_only gain_early
assert_kernel_only inactive

end TetraStereo.Engine.RingSaddle.Depth
