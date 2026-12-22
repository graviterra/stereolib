import TetraStereo.Engine.RingRotorSplitWienerProductWeights
import TetraStereo.Engine.RingRotorSplitExtremaRankIndep

/-!
# From a factored joint Laplace transform to independence

First remove the earlier-time discount while retaining the final-duration
weight. Then remove the final-duration discount. Both steps permit events
defined by almost everywhere measurable observations.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

variable [IsProbabilityMeasure μ] {U V : Ω → ℝ}

theorem test_discount_int (hv : AEMeasurable V μ) (hn : 0 ≤ᵐ[μ] V) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => exp (-(t*V ω))) μ := by
  refine Integrable.of_bound ((aemeasurable_const.mul hv).neg.exp).aestronglyMeasurable
    1 ?_
  filter_upwards [hn] with ω hw
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht hw)

theorem test_laplace {D : Set Ω} (hd : NullMeasurableSet D μ)
    (hv : AEMeasurable V μ) (hn : 0 ≤ᵐ[μ] V)
    (h : ∀ t : ℝ, 0 ≤ t → (∫ ω in D, exp (-(t*V ω)) ∂μ) =
      μ.real D * ∫ ω, exp (-(t*V ω)) ∂μ) {T : Set ℝ} (ht : MeasurableSet T) :
    μ.real (D ∩ V ⁻¹' T) = μ.real D * μ.real (V ⁻¹' T) := by
  let F := D.indicator (fun _ => (1:ℝ))
  have hf : Integrable F μ := (integrable_const _).indicator₀ hd
  have hp : 0 ≤ᵐ[μ] F := Eventually.of_forall fun _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hg : Integrable (fun _ => μ.real D) μ := integrable_const _
  have hk : ∀ t : ℝ, 0 ≤ t →
      (∫ ω, F ω * exp (-(t*V ω)) ∂μ) = ∫ ω, μ.real D * exp (-(t*V ω)) ∂μ := by
    intro t ht'
    unfold F
    simp_rw [← indicator_mul_left D (fun _ => (1:ℝ)) (fun ω => exp (-(t*V ω))),one_mul]
    rw [integral_indicator₀ hd,integral_const_mul,h t ht']
  have he := weighted_laplace hv hn hf hg hp (Eventually.of_forall (fun _ => measureReal_nonneg)) hk ht
  unfold F at he
  have hd' : NullMeasurableSet D (μ.restrict (V ⁻¹' T)) := hd.mono Measure.restrict_le_self
  rw [integral_indicator₀ hd',setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    mul_one,measureReal_restrict_apply₀ hd',mul_comm (μ.real (V ⁻¹' T))] at he
  exact he

theorem independent_of_laplace {G : MeasurableSpace Ω} (hu : AEMeasurable U μ) (hv : AEMeasurable V μ)
    (hu' : 0 ≤ᵐ[μ] U) (hv' : 0 ≤ᵐ[μ] V) (hg : G ≤ m)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ A, MeasurableSet[G] A →
      (∫ ω in A, exp (-(s*U ω)) * exp (-(t*V ω)) ∂μ) =
        (∫ ω in A, exp (-(s*U ω)) ∂μ) * ∫ ω, exp (-(t*V ω)) ∂μ) :
    ProbabilityTheory.Indep (G ⊔ MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap V inferInstance) μ := by
  letI : MeasurableSpace Ω := m
  apply rank_indep hu hv hg
  intro A ha S T hS hT
  have ha' := hg _ ha
  have hd := ha'.nullMeasurableSet.inter (hu.nullMeasurableSet_preimage hS)
  refine test_laplace hd hv hv' ?_ hT
  intro t ht
  let f ω := exp (-(t*V ω))
  let z := ∫ ω, f ω ∂μ
  have hf : Integrable f μ := test_discount_int hv hv' ht
  have hp : 0 ≤ᵐ[μ.restrict A] f := Eventually.of_forall fun _ => (exp_pos _).le
  have hz : 0 ≤ z := integral_nonneg fun _ => (exp_pos _).le
  have he : ∀ s : ℝ, 0 ≤ s → (∫ ω in A, f ω * exp (-(s*U ω)) ∂μ) =
      ∫ ω in A, z * exp (-(s*U ω)) ∂μ := by
    intro s hs
    simp_rw [mul_comm (f _),integral_const_mul,mul_comm z]
    exact h s t hs ht A ha
  have hh := weighted_laplace hu.restrict (ae_restrict_of_ae hu') hf.integrableOn
    (integrable_const z) hp (Eventually.of_forall (fun _ => hz)) he hS
  rw [Measure.restrict_restrict' ha',inter_comm,setIntegral_const,smul_eq_mul] at hh
  exact hh

assert_kernel_only independent_of_laplace
variable {ℱ : Filtration ℝ m} {B : ℝ → Ω → ℝ} {C : ℝ}

/-- At any fixed positive terminal width, the duration of the final
traversal is independent of the entire record curve together with the
earlier extremum time. -/
theorem Process.gap_independent (P : Process μ ℱ B) (hc : 0 < C) :
    ProbabilityTheory.Indep (curveData B C ⊔ MeasurableSpace.comap (earlier B C) inferInstance)
      (MeasurableSpace.comap (finalDuration B C) inferInstance) μ := by
  have hv : AEMeasurable (finalDuration B C) μ :=
    (P.time_meas C).aemeasurable.sub (P.earlier_meas hc)
  refine independent_of_laplace (P.earlier_meas hc) hv ?_ ?_
    ((P.curve_le_history C).trans (P.history_sub C)) ?_
  · filter_upwards [P.path,P.last_turn hc] with ω hp hw
    change 0 ≤ earlier B C ω
    rw [earlier,hw.1]
    exact hp.hit_nonneg _
  · filter_upwards [P.path,P.last_turn hc,(P.restart hc).valid hc] with ω hp hw h
    change 0 ≤ finalDuration B C ω
    rw [finalDuration,earlier,hw.1]
    exact sub_nonneg.mpr (hp.hit_mono h.below.le)
  · intro s t hs ht A ha
    exact P.discount_factorization hc hs ht A ha

assert_kernel_only Process.gap_independent
end TetraStereo.Engine.RingSaddle.Wiener
