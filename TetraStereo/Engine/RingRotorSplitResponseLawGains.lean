import TetraStereo.Engine.RingRotorSplitResponseLaw
import TetraStereo.Engine.RingRotorSplitResponseCoupled

/-!
# Gain probabilities from the actual precision recursion

The gain divides the displacement noise amplitude by k on the same record.
Only the clocks are random here. A common coupling is supplied.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {c d : ℝ} [IsProbabilityMeasure μ]
open Response.Clock
variable {X : ℕ → Ω → ℕ → ℝ} {L : ℕ → ℝ} {N : ℕ → Option ℕ} {v a k y : ℝ}

def factorGain (X : ℕ → Ω → ℕ → ℝ) (L : ℕ → ℝ) (N : ℕ → Option ℕ)
    (a k c : ℝ) (n : ℕ) (ω : Ω) :=
  SplitExit.record a (c * L n + log k) (X n ω) (N n) /
  SplitExit.record a (c * L n) (X n ω) (N n)

theorem factorGain_meas (hm : ∀ n i, Measurable (fun ω => X n ω i))
    (L : ℕ → ℝ) (N : ℕ → Option ℕ) (a k c : ℝ) (n : ℕ) :
    Measurable (factorGain X L N a k c n) :=
  (SplitExit.record_measurable (hm n) _ _ _).div (SplitExit.record_measurable (hm n) _ _ _)

/-- Any bounded continuous test, or any bounded measurable test continuous
only at the two limiting gains, converges to the equiprobable average. -/
theorem Process.gain_test (H : Process μ ℱ B)
    (ha : 0 ≤ a) (hc : 0 < c) (hn : Long N L v)
    (hx : ∀ᵐ ω ∂μ, Tracks (track B ω) (fun n => SplitExit.walk (X n ω)) L v)
    (hm : ∀ n i, Measurable (fun ω => X n ω i)) (hk : 0 < k)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hb : ∀ x, ‖φ x‖ ≤ M)
    (h₁ : ContinuousAt φ 1) (h₂ : ContinuousAt φ (k^2)) :
    Tendsto (fun n => ∫ ω, φ (factorGain X L N a k c n ω) ∂μ)
      atTop (𝓝 ((φ 1 + φ (k^2)) / 2)) :=
  H.two_atom_test hc (factorGain_meas hm L N a k c)
    (H.gain_limit ha hc hn hx hk) hφ hb h₁ h₂

theorem Process.gain_cdf (H : Process μ ℱ B)
    (ha : 0 ≤ a) (hc : 0 < c) (hn : Long N L v)
    (hx : ∀ᵐ ω ∂μ, Tracks (track B ω) (fun n => SplitExit.walk (X n ω)) L v)
    (hm : ∀ n i, Measurable (fun ω => X n ω i)) (hk : 0 < k)
    (h₁ : 1 ≠ y) (h₂ : k^2 ≠ y) :
    Tendsto (fun n => μ.real {ω | factorGain X L N a k c n ω ≤ y}) atTop
      (𝓝 (((if 1 ≤ y then 1 else 0) + (if k^2 ≤ y then 1 else 0) : ℝ) / 2)) :=
  H.two_atom_cdf hc (factorGain_meas hm L N a k c) (H.gain_limit ha hc hn hx hk) h₁ h₂

/-- A cutoff strictly inside the gap decodes the current endpoint eventually. -/
theorem Process.gain_bit (H : Process μ ℱ B)
    (ha : 0 ≤ a) (hc : 0 < c) (hn : Long N L v)
    (hx : ∀ᵐ ω ∂μ, Tracks (track B ω) (fun n => SplitExit.walk (X n ω)) L v)
    (hk : 0 < k) (hy : y ∈ Ioo 1 (k^2)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      (if y < factorGain X L N a k c n ω then (1:ℝ) else 0) =
      Extrema.mark (track B ω) c := by
  filter_upwards [H.gain_limit ha hc hn hx hk] with ω hw
  rcases Extrema.mark_cases (track B ω) c with h|h
  · rw [h,mul_zero,add_zero] at hw
    filter_upwards [hw.eventually (gt_mem_nhds hy.1)] with n hn'
    exact (if_neg hn'.not_gt).trans h.symm
  · rw [h,mul_one,show 1 + (k^2-1) = k^2 by ring] at hw
    filter_upwards [hw.eventually (lt_mem_nhds hy.2)] with n hn'
    exact (if_pos hn').trans h.symm

def splitGain (X : ℕ → Ω → ℕ → ℝ) (L : ℕ → ℝ) (N : ℕ → Option ℕ)
    (a k y c d : ℝ) (n : ℕ) :=
  {ω | (if y < factorGain X L N a k c n ω then (1:ℝ) else 0) ≠
    (if y < factorGain X L N a k d n ω then (1:ℝ) else 0)}

/-- Different threshold decisions at two scales. One shared schedule is essential. -/
theorem Process.gain_disagreement (H : Process μ ℱ B)
    (ha : 0 ≤ a) (hc : 0 < c) (hn : Long N L v)
    (hx : ∀ᵐ ω ∂μ, Tracks (track B ω) (fun n => SplitExit.walk (X n ω)) L v)
    (hm : ∀ n i, Measurable (fun ω => X n ω i)) (hk : 0 < k)
    (hy : y ∈ Ioo 1 (k^2)) (hd : c ≤ d) :
    Tendsto (fun n => μ.real (splitGain X L N a k y c d n)) atTop
      (𝓝 ((1 - (c/d)^2) / 2)) := by
  have he := H.sign_chain.parity c d hc hd univ MeasurableSet.univ
  rw [univ_inter,probReal_univ,one_mul] at he
  let E := {ω | Extrema.mark (track B ω) c ≠ Extrema.mark (track B ω) d}
  have hv : μ.real E = (1 - (c/d)^2) / 2 := by
    simpa only [E,Switch.change,Switch.flip,orientation,ne_eq,sub_left_inj,
      mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)] using he
  have hE : MeasurableSet E := (measurableSet_eq_fun (H.mark_meas c) (H.mark_meas d)).compl
  have hg (s) (n) : Measurable (fun ω =>
      if y < factorGain X L N a k s n ω then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (factorGain_meas hm L N a k s n))
      measurable_const measurable_const
  have hA (n) : MeasurableSet (splitGain X L N a k y c d n) :=
    (measurableSet_eq_fun (hg c n) (hg d n)).compl
  rw [← hv]
  simp_rw [← integral_indicator_one (hA _),← integral_indicator_one hE]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (measurable_one.indicator (hA n)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with ω
    simp only [indicator]
    split <;> simp
  filter_upwards [H.gain_bit ha hc hn hx hk hy,H.gain_bit ha (hc.trans_le hd) hn hx hk hy]
    with ω hu hw
  apply tendsto_const_nhds.congr'
  filter_upwards [hu,hw] with n hu' hw'
  simp only [E,indicator,splitGain,mem_setOf_eq,hu',hw']
  by_cases h : Extrema.mark (track B ω) c = Extrema.mark (track B ω) d <;> simp [h]

theorem Process.halving_disagreement (H : Process μ ℱ B)
    (ha : 0 ≤ a) (hc : 0 < c) (hn : Long N L v)
    (hx : ∀ᵐ ω ∂μ, Tracks (track B ω) (fun n => SplitExit.walk (X n ω)) L v)
    (hm : ∀ n i, Measurable (fun ω => X n ω i)) :
    Tendsto (fun n => μ.real (splitGain X L N a 2 2 c (2*c) n)) atTop (𝓝 (3/8)) := by
  have h := H.gain_disagreement ha hc hn hx hm (by norm_num : (0:ℝ) < 2)
    (y := 2) (by norm_num) (d := 2*c) (by linarith)
  rwa [show (1 - (c/(2*c))^2) / 2 = 3/8 from Switch.doubled hc] at h

assert_kernel_only Process.gain_test
assert_kernel_only Process.gain_cdf
assert_kernel_only Process.gain_disagreement
assert_kernel_only Process.halving_disagreement
end TetraStereo.Engine.RingSaddle.Wiener
