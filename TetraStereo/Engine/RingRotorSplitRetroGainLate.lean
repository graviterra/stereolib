import TetraStereo.Engine.RingRotorSplitRetroGrow

/-! # Post-completion gain from the mirror product and the inactive endpoint -/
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

theorem shifted_product (hl : Tendsto ℓ atTop atTop) (d c : ℝ) :
    Tendsto (fun i => (exp (2*(ℓ i+d))+c^2)/(exp (2*ℓ i)+c^2)) atTop (𝓝 (exp (2*d))) := by
  have h := (tendsto_const_nhds (x := c^2)).div_atTop
    (tendsto_exp_atTop.comp (hl.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  have ht := (h.const_add (exp (2*d))).div (h.const_add 1) (by norm_num)
  rw [add_zero,add_zero,div_one] at ht
  apply ht.congr'
  filter_upwards with i
  simp only [Pi.div_apply,Function.comp_apply,mul_add,exp_add]
  field_simp

omit [MeasurableSpace Ω] in
theorem scaled_product (ha : 0 ≤ a) (ha' : a < 1) (X : ℕ → Ω → ℝ) (ω : Ω) (L : ℝ) :
    (target X a L ω+Mirror.offset a)*(target (-X) a L ω+Mirror.offset a) =
      exp (2*L)+(Mirror.offset a)^2 := by
  have hr : ∀ i, 0 < listRatio X ω i := fun _ => exp_pos _
  rw [target,target,dual_neg,Mirror.infinite_product ha ha' (exp_pos _) hr,
    exp_neg,one_div,inv_inv]

omit [MeasurableSpace Ω] in
theorem full_gain (ha : 0 ≤ a) (ha' : a < 1) (hf : Extrema.Path f)
    (hd : NoDelay f) (hp : 0 < Extrema.high f 1)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v)
    (d : ℝ) :
    Tendsto (fun i => target X a (ℓ i+d) (w i) / target X a (ℓ i) (w i))
      atTop (𝓝 (1+(exp (2*d)-1)*Extrema.mark f 1)) := by
  rcases Extrema.mark_cases f 1 with hm|hm
  · rw [hm,mul_zero,add_zero]
    have hz := inactive ha ha' hf hd hm hw h 0
    simp only [add_zero] at hz
    exact ratio_match (inactive ha ha' hf hd hm hw h d) hz
  rw [hm,mul_one,add_sub_cancel]
  have hn : NoDelay (-f) := by simpa only [NoDelay,Extrema.hit_neg] using hd
  have he : Extrema.mark (-f) 1 = 0 := by rw [hf.mark_neg zero_lt_one,hm,sub_self]
  have hw' : ∀ i j, |(-X) j (w i)| ≤ K := by simpa only [Pi.neg_apply,abs_neg] using hw
  have hi := inactive ha ha' hf.neg hn he hw' (reverse_tracks h)
  have hz := hi 0
  simp only [add_zero] at hz
  have hx := Mirror.offset_pos ha ha'
  have hy := offset_stable (ratio_match (hi d) hz)
    (fun i => target_positive ha ha' (-X) (ℓ i) (w i)) hx
  have ht := (shifted_product h.large d (Mirror.offset a)).div hy one_ne_zero
  rw [div_one] at ht
  have hg := target_grows ha ha' hf hd hp hw h 0
  simp only [add_zero] at hg
  refine remove_offset ?_ (target_grows ha ha' hf hd hp hw h d) hg hx
  apply ht.congr'
  filter_upwards with i
  rw [Pi.div_apply,←scaled_product ha ha' X (w i),←scaled_product ha ha' X (w i)]
  have h₁ := target_positive ha ha' X (ℓ i) (w i)
  have h₂ := target_positive ha ha' (-X) (ℓ i) (w i)
  have h₃ := target_positive ha ha' (-X) (ℓ i+d) (w i)
  field_simp

omit [MeasurableSpace Ω] in
theorem gain_later (ha : 0 ≤ a) (ha' : a < 1) (hf : Extrema.Path f)
    (hd : NoDelay f) (hp : 0 < Extrema.high f 1)
    (hw : ∀ i j, |X j (w i)| ≤ K) (h : Tracks f (fun i j => pos X j (w i)) ℓ v)
    (ht : Extrema.hit f 1 < u) (hk : 0 < k) :
    Tendsto (fun i => gainAt X a (ℓ i) v u k (w i)) atTop
      (𝓝 (1+(k^2-1)*Extrema.mark f 1)) := by
  have hz := share_later ha ha' hf hd ht hw h 0
  simp only [add_zero] at hz
  have he := share_later ha ha' hf hd ht hw h (log k)
  have hg := full_gain ha ha' hf hd hp hw h (log k)
  rw [two_mul,exp_add,exp_log hk,←sq] at hg
  have hx := (he.div hz one_ne_zero).mul hg
  rw [div_one,one_mul] at hx
  apply hx.congr'
  filter_upwards with i
  simp only [gainAt,Pi.div_apply]
  rw [div_div_div_comm,div_mul_cancel₀ _ (div_ne_zero
    (target_positive ha ha' X _ _).ne' (target_positive ha ha' X _ _).ne')]

assert_kernel_only full_gain
assert_kernel_only gain_later

end TetraStereo.Engine.RingSaddle.Depth
