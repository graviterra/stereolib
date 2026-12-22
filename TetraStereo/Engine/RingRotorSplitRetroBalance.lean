import TetraStereo.Engine.RingRotorSplitRetroDrift

/-! # A finite-scale estimate for the price of foresight -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ] {N M : ℕ}

theorem Online.saved_area (H : Online μ ℱ X K v) (B : Band a β K L δ M)
    (hv : Rule ℱ V) (hn : ∀ ω, V ω ≤ N) (hm : N ≤ M)
    (hs : ∀ ω, ∀ i < V ω, span X i ω < L-δ) :
    |L*(fee μ V - fee μ (min V (hindsight X a β L))) - area μ X V N| ≤
      (δ+K)*fee μ V + (N:ℝ)*(L*(∫ ω, remainder X L M ω ∂μ)) := by
  rw [← hv.sum_complete hn (retro_meas H.measurable B.damping B.strict B.small L),
    ← hv.sum_time hn]
  unfold area
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have he : (N:ℝ)*(L*(∫ ω, remainder X L M ω ∂μ)) =
      ∑ _i ∈ Finset.range N, L*(∫ ω, remainder X L M ω ∂μ) := by simp
  rw [he,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => H.forecast B (hv.ongoing_seen i)
    ((Finset.mem_range.mp hi).le.trans hm) (fun ω hw => hs ω i hw)

theorem fee_min {W T : Ω → ℕ} (hn : ∀ ω, V ω ≤ N)
    (hv : Rule ℱ V) (hw : Measurable W) (hi : Integrable (fun ω => (W ω : ℝ)) μ)
    (ht : Integrable (fun ω => (T ω : ℝ)) μ)
    (hx : ∀ ω, V ω ≤ T ω) (hy : ∀ ω, W ω ≤ T ω) :
    fee μ (min V W) ≤ fee μ W ∧
    fee μ W ≤ fee μ (min V W) + fee μ T - fee μ V := by
  have hh := hv.count_int (μ := μ) hn
  have hj : Integrable (fun ω => ((min V W ω):ℝ)) μ := by
    apply hh.mono'
      ((measurable_from_nat (f := fun i : ℕ => (i:ℝ))).comp (hv.meas.min hw)).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (min_le_left _ _)
  refine ⟨integral_mono hj hi (fun ω => Nat.cast_le.mpr (min_le_right _ _)),?_⟩
  unfold fee
  rw [← integral_add' hj ht,← integral_sub (hj.add ht) hh]
  apply integral_mono hi
  · exact (hj.add ht).sub hh
  intro ω
  change (W ω:ℝ) ≤ (min (V ω) (W ω):ℕ) + (T ω:ℝ) - (V ω:ℝ)
  rw [le_sub_iff_add_le]
  have := hx ω
  have := hy ω
  exact_mod_cast (show W ω + V ω ≤ min (V ω) (W ω) + T ω by omega)

theorem balance_numbers {t w h u c p q : ℝ}
    (hv : 0 < v) (hL : 0 < L) (hd : 0 < δ) (hw0 : 0 ≤ w)
    (hu : u ≤ h) (hh : h ≤ u+t-w)
    (hs : |L*(w-u)-c| ≤ p) (hc : |v*(3*c-(L-δ)*w)| ≤ q) :
    |3*v*L*h-2*v*L*t| ≤ 2*v*L*(t-w) + 3*v*p + q + v*δ*w := by
  have hw : w ≤ t := by linarith
  obtain ⟨hs1,hs2⟩ := abs_le.mp hs
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  have hp := mul_pos hv hL
  have hz := mul_le_mul_of_nonneg_left hw hp.le
  have he := mul_le_mul_of_nonneg_left hu hp.le
  have he' := mul_le_mul_of_nonneg_left hh hp.le
  have hq := mul_le_mul_of_nonneg_left hs1 hv.le
  have hq' := mul_le_mul_of_nonneg_left hs2 hv.le
  have hy : 0 ≤ v*δ*w := by positivity
  exact abs_le.mpr ⟨by linarith only [he,hq',hc2,hy],by linarith only [hz,he',hq,hc1]⟩

theorem Online.balance (H : Online μ ℱ X K v) (B : Band a β K L δ M)
    (hr : 0 < L-δ) (hm : N ≤ M)
    (hi : Integrable (fun ω => (hindsight X a β L ω:ℝ)) μ)
    (ht : Integrable (fun ω => (firstCert X a β L ω:ℝ)) μ) :
    let T := firstCert X a β L
    let W := window X T (L-δ) N
    |3*v*L*fee μ (hindsight X a β L) - 2*v*L*fee μ T| ≤
    2*v*L*(fee μ T-fee μ W) +
      3*v*((δ+K)*fee μ W + N*(L*(∫ ω, remainder X L M ω ∂μ))) +
      (K^3*fee μ W + 2*K*(L-δ+K)^2+(L-δ)^3*μ.real (early X (L-δ) W N)) +
      v*δ*fee μ W := by
  let T := firstCert X a β L
  let W := window X T (L-δ) N
  have hv : Rule ℱ W := H.window_rule (H.online_cert B.damping B.strict B.small L) _ _
  have hn (ω : Ω) : W ω ≤ N := (window_cap _ _ _ _ _).2
  have hw (ω : Ω) : W ω ≤ T ω := (window_cap _ _ _ _ _).1
  have hs (ω : Ω) (i : ℕ) (hi : i < W ω) := window_before hi
  obtain ⟨hu,hh⟩ := fee_min hn hv (retro_meas H.measurable B.damping B.strict B.small L)
    hi ht hw (retro_le X L B.damping B.strict B.small)
  exact balance_numbers H.nondegenerate B.scale B.margin (integral_nonneg fun _ => Nat.cast_nonneg _) hu hh
    (H.saved_area B hv hn hm hs) (H.draw_area hv hr hn hs)

assert_kernel_only Online.balance

end TetraStereo.Engine.RingSaddle.Depth
