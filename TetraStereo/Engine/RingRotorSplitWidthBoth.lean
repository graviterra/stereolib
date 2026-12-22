import TetraStereo.Engine.RingRotorSplitWidthAll

/-! # Opposite extremal growth on the same realization -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K c : ℝ}

theorem WalkLaw.both (h : WalkLaw μ X K) (hK : 0 < K) :
    ∀ᵐ ω ∂μ, Sharp (fun n => walk X n ω) ∧ Sharp (fun n => -walk X n ω) := by
  have hr : WalkLaw μ (-X) K := by
    refine ⟨fun i => (h.meas i).neg,?_,?_,?_,?_,?_⟩
    · exact h.independent.comp (γ := fun _ => ℝ) (fun _ x => -x) (fun _ => measurable_id.neg)
    · exact fun i => (h.same i).comp measurable_id.neg
    · simpa only [Pi.neg_apply,abs_neg] using h.support
    · simp only [Pi.neg_apply,integral_neg,h.center,neg_zero]
    · simpa only [Pi.neg_apply,variance_neg] using h.positive
  filter_upwards [h.sharp hK,hr.sharp hK] with ω ha hb
  exact ⟨ha,by simpa only [walk,Pi.neg_apply,Finset.sum_neg_distrib] using hb⟩

variable {y : ℕ → ℝ}
theorem Sharp.stretched (h : Sharp y) {γ : ℝ} (hc : 0 < c) :
    Summable (fun n => exp (y n - c*(n:ℝ)^γ)) ↔ 1/2 < γ := by
  refine ⟨fun hs => ?_,fun hγ => h.2 _ ⟨c,γ,hc,hγ,Eventually.of_forall (fun _ => le_rfl)⟩⟩
  by_contra! hγ
  apply h.1 (fun n => c * (n:ℝ)^γ) _ hs
  refine ⟨c,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hγ) hc.le

theorem Sharp.power (h : Sharp y) {m : ℕ → ℝ} {s : ℝ} (hm : Power.Size m s) (hs : 0 ≤ s) :
    ¬ Summable (fun n => m n * exp (y n)) := by
  obtain ⟨a,_,ha,_,hm⟩ := hm
  intro hh
  refine h.1 (fun n => s * log n) ?_ ?_
  swap
  · apply (hh.mul_left a⁻¹).of_norm_bounded_eventually_nat
    filter_upwards [hm,eventually_gt_atTop 0] with n hn hp
    have he : exp (y n - s*log n) = (n:ℝ)^(-s) * exp (y n) := by
      rw [rpow_def_of_pos (by positivity : (0:ℝ) < n), ← exp_add]
      congr 1
      ring
    rw [Real.norm_of_nonneg (exp_pos _).le,he, inv_mul_eq_div]
    rw [le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_right hn.1 (exp_pos (y n)).le]
  · refine ⟨s,?_⟩
    filter_upwards [eventual_log (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1/2)]
      with n hn
    rw [sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (by linarith) hs

assert_kernel_only WalkLaw.both
assert_kernel_only Sharp.stretched
assert_kernel_only Sharp.power
end TetraStereo.Engine.RingSaddle.Width
