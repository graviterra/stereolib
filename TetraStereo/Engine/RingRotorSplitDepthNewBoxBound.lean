import TetraStereo.Engine.RingRotorSplitDepthNewBox

/-! # A failure probability bound for a deterministic barrier -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ]

theorem Online.box_bound (H : Online μ ℱ X K v) (hv : Rule ℱ V)
    (hL : 0 < L) (hh : h ∈ Icc 0 L) {n : ℕ} (hn : 0 < n)
    (E : Set Ω) (hit : ∀ᵐ ω ∂μ, ω ∈ box X V L h δ n → h ≤ stopped X L h n ω → ω ∈ E) :
    δ * μ.real (box X V L h δ n) ≤ (L+K)*μ.real E + L * residual K v L n := by
  let A := box X V L h δ n
  let F := toMeasurable μ E
  have ha := ℱ.le n _ (H.box_seen hv L h δ n)
  have hf : MeasurableSet F := measurableSet_toMeasurable μ E
  have hs := (bounded_integrable (stopped_measurable H.measurable L h n)
    (H.toClock.norm_bound hh n)).1
  have hl := live_int (μ := μ) L h (stopped_measurable H.measurable L h n)
  have hi : Integrable (fun ω => stopped X L h n ω - (h-L)) μ := hs.sub (integrable_const _)
  have hj : Integrable (F.indicator (1 : Ω → ℝ)) μ := (integrable_const (1:ℝ)).indicator hf
  have hk := H.nonneg
  have hub : (∫ ω in A, stopped X L h n ω - (h-L) ∂μ) ≤ ∫ ω,
      (L+K)*F.indicator (1 : Ω → ℝ) ω + L* live L h (stopped X L h n ω) ∂μ := by
    rw [← integral_indicator ha]
    apply integral_mono_ae (hi.indicator ha) ((hj.const_mul _).add (hl.const_mul _))
    filter_upwards [H.toClock.ae_bound,hit] with ω hw ht
    have hb : stopped X L h n ω ∈ Icc (h-L-K) (h+K) := frozen_bound hh hk hw n
    have hz : 0 ≤ F.indicator (1 : Ω → ℝ) ω := indicator_nonneg (fun _ _ => zero_le_one) _
    simp only [Pi.add_apply]
    have hp := mul_nonneg (add_nonneg hL.le hk) hz
    by_cases hm : ω ∈ A
    · rw [indicator_of_mem hm]
      by_cases hu : h ≤ stopped X L h n ω
      · rw [indicator_of_mem (show ω ∈ F from subset_toMeasurable μ E (ht hm hu)),Pi.one_apply]
        rcases live_cases L h (stopped X L h n ω) with ⟨_,e⟩|⟨_,e⟩ <;>
          rw [e] <;> linarith [hb.2]
      rcases live_cases L h (stopped X L h n ω) with ⟨_,e⟩|⟨g,e⟩
      · rw [e]; linarith
      have : stopped X L h n ω < h-L := lt_of_not_ge fun y => g ⟨y,lt_of_not_ge hu⟩
      rw [e]; linarith
    · rw [indicator_of_notMem hm]
      rcases live_cases L h (stopped X L h n ω) with ⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;> linarith
  have hz := H.box_surplus hv hh δ n
  have eq : μ.real F = μ.real E := by simp [measureReal_def,F]
  rw [integral_add (hj.const_mul _) (hl.const_mul _),integral_const_mul,
    integral_const_mul,integral_indicator_one hf,eq] at hub
  simp_rw [← sub_sub] at hz
  rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at hz
  refine le_trans ?_ (hub.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (H.toClock.late_le hh hn) hL.le)))
  rw [mul_comm]
  exact sub_nonneg.mp hz

assert_kernel_only Online.box_bound
end TetraStereo.Engine.RingSaddle.Depth
