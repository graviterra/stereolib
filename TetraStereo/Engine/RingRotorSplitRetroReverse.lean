import TetraStereo.Engine.RingRotorSplitRetroMeans

/-! # A one-sided certificate also forces success with reversed timing -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Mirror

theorem reverse_algebra {d c x y P Q R : ℝ}
    (hb : 0 < β) (hb' : β < 1) (hd : 0 < d) (hc : 0 < c) (hy : c ≤ y)
    (hp : 0 < P) (hx : x ≤ P) (hq : 0 < Q)
    (he : R = (P+d)*(Q+d)) (hf : 0 < R/(y+d)-d)
    (hs : β ≤ x / (R/(y+d)-d)) : β^2*c/(c+d)*Q ≤ y := by
  have hy' := hc.trans_le hy
  rw [le_div_iff₀ hf,he] at hs
  have hh : β*((P+d)*(Q+d)) ≤ (P+β*d)*(y+d) := by
    rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ (by positivity)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (add_le_add hx le_rfl) (by positivity))
  have hu : β*Q ≤ y+d := by
    apply le_of_mul_le_mul_left _ (show 0 < P+d by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right
      (show P+β*d ≤ P+d by nlinarith) (by positivity : 0 ≤ y+d),
      show 0 ≤ β*(P+d)*d by positivity]
  have he' := mul_le_mul_of_nonneg_left hu hc.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [he',mul_le_mul_of_nonneg_right hy hd.le,
    mul_le_mul_of_nonneg_right hb'.le (show 0 ≤ β*c*Q by positivity)]

omit [MeasurableSpace Ω] in
theorem reverse_le (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1)
    (hL : 0 < L) {ω : Ω} (hw : ∀ i, |X i ω| ≤ K) :
    hindsight (-X) a (discount K a β) L ω ≤ firstCert X a β L ω := by
  let z := listRatio X ω
  have hz : ∀ i, 0 < z i := fun i => exp_pos _
  have ht := exp_pos (-(2*L))
  have hp := total_pos ha ha' ht hz
  have hq := total_pos ha ha' ht (dual_pos hz)
  let n := firstCert X a β L ω
  have hn : 0 < n := by
    have h := (retrospect X L ha ha' hb' ω).1
    have hg : 0 < hindsight X a β L ω := by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e] at h
      exact (mul_pos hb hp).not_ge h
    exact hg.trans_le (retro_le X L ha ha' hb' ω)
  have hy := floor_score ha hL (X := -X) (ω := ω)
    (fun i => by simpa only [Pi.neg_apply,abs_neg] using hw i) hn
  rw [score,dual_neg] at hy
  have hg := (discount_mem ha ha' hb hb' K).2.trans hb'
  refine (retrospect (-X) L ha ha' hg ω).2 _ ?_
  rw [target,score,dual_neg]
  exact reverse_algebra hb hb' (offset_pos ha ha') (floor_pos ha K) hy hp
    (partial_le ha ha' ht hz _) hq (infinite_product ha ha' ht hz).symm
    (hp.trans_le (upper_bound ha ha' ht hz _)) (cert_stop X L ha ha' hb' ω).1

assert_kernel_only reverse_le

end TetraStereo.Engine.RingSaddle.Depth
