import TetraStereo.Engine.RingRotorSplitBiasNewStopped
import TetraStereo.Engine.RingRotorSplitPoissonBiasCurve
import TetraStereo.Engine.RingRotorSplitSwitchTilt

/-! # Optimal sign inference for actual Brownian paths with opposite drifts -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath SplitTime Clock
variable [IsProbabilityMeasure μ] {c k : ℝ}

theorem Process.drift_ae (P : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ)
    {A : Set BrownianPath} (hA : MeasurableSet[P.canonical.history c] A)
    (h : ∀ᵐ ω ∂P.law 0, ω ∈ A) : ∀ᵐ ω ∂P.law k, ω ∈ A := by
  letI := P.canonical.tilt_probability hc k
  have hm := P.canonical.history_sub _ _ hA
  exact (mem_ae_iff_prob_eq_one hm).mpr ((P.drift_stopped hc hA k).trans
    ((mem_ae_iff_prob_eq_one hm).mp
      ((withDensity_absolutelyContinuous _ _).ae_le h)))

theorem Process.drift_risk (P : Process μ ℱ B) (hc : 0 ≤ c)
    {p : BrownianPath → ℝ} (hp : Measurable[P.canonical.history c] p) (k : ℝ) :
    signRisk (P.law k) (P.law (-k)) p =
    signRisk (stoppedTilt atTime k c (P.law 0)) (stoppedTilt atTime (-k) c (P.law 0)) p := by
  rw [signRisk,signRisk,P.drift_integral hc hp, P.drift_integral hc (measurable_const.sub hp)]

theorem Process.drift_up (P : Process μ ℱ B) (hc : 0 < c) (hk : k ≠ 0) :
    (P.law (-k)).real (finishUp atTime c) = signError (2*k*c) := by
  have Q := P.canonical
  have hm : MeasurableSet[Q.history c] (finishUp atTime c) :=
    ⟨Q.up_meas c,(Q.seen_mark c).known (Q.range_stop c) (measurableSet_singleton 1)⟩
  rw [measureReal_def,P.drift_stopped hc.le hm]
  exact Q.tilt_up_negative hc hk

/-- One curve-measurable randomized test (in fact a bit) is optimal for
all positive bias magnitudes against all stopped-path competitors. -/
theorem Process.drift_sign (P : Process μ ℱ B) (hc : 0 < c) :
    ∃ E : Set BrownianPath, MeasurableSet[curveData atTime c] E ∧
      (∀ k, E =ᵐ[P.law k] finishUp atTime c) ∧
      ∀ k > 0, let R := signRisk (P.law k) (P.law (-k))
      R (E.indicator 1) = signError (2*k*c) ∧
        ∀ p : BrownianPath → ℝ, Measurable[P.canonical.history c] p →
          (∀ ω, p ω ∈ Icc (0:ℝ) 1) → signError (2*k*c) ≤ R p := by
  have Q := P.canonical
  obtain ⟨E,hE,ha,h⟩ := Q.curve_sign_decision hc
  have hh := Q.curve_le_history _ _ hE
  refine ⟨E,hE,?_,?_⟩
  · intro k
    have hm : MeasurableSet[Q.history c] (finishUp atTime c) :=
      ⟨Q.up_meas c,(Q.seen_mark c).known (Q.range_stop c) (measurableSet_singleton 1)⟩
    have he : MeasurableSet[Q.history c] {ω | E ω = finishUp atTime c ω} := by
      have he' : {ω | E ω = finishUp atTime c ω} =
          (E ∩ finishUp atTime c) ∪ (Eᶜ ∩ (finishUp atTime c)ᶜ) := by
        ext ω
        change (E ω = finishUp atTime c ω) ↔
          (E ω ∧ finishUp atTime c ω) ∨ (¬E ω ∧ ¬finishUp atTime c ω)
        rw [eq_iff_iff]
        tauto
      rw [he']
      exact (hh.inter hm).union (hh.compl.inter hm.compl)
    exact P.drift_ae hc.le k he ha
  · intro k hk R
    refine ⟨(P.drift_risk hc.le ((show Measurable[Q.history c] (1 : BrownianPath → ℝ) from measurable_const).indicator hh) k).trans (h k hk).1,?_⟩
    intro p hp hb
    exact ((h k hk).2 p (hp.mono (Q.history_sub _) le_rfl) hb).trans_eq
      (P.drift_risk hc.le hp k).symm

/-- The product density on the range curve now concerns the law of
the genuine drifted path on the common observation space. -/
theorem Process.drift_density (P : Process μ ℱ B) (hc : 0 < c) (hk : k ≠ 0) :
    ∃ g : BrownianPath → ℝ, Measurable[curveData atTime c] g ∧ Integrable g (P.law 0) ∧
      (∀ᵐ ω ∂P.law 0, 0 < g ω ∧ g ω = rangeFactor |k| c *
        (∏' r : Extrema.turns (track atTime ω) 0 c, rangeFactor |k| r) *
          exp (k * location atTime c ω)) ∧
      ∀ A : Set BrownianPath, MeasurableSet[curveData atTime c] A →
        (P.law k).real A = ∫ ω in A, g ω ∂P.law 0 := by
  obtain ⟨g,hg,hi,hf,h⟩ := P.canonical.tilt_density hc hk
  refine ⟨g,hg,hi,hf,?_⟩
  intro A hA
  rw [measureReal_def,P.drift_stopped hc.le (P.canonical.curve_le_history c _ hA)]
  exact h A hA

assert_kernel_only Process.drift_up
assert_kernel_only Process.drift_sign
assert_kernel_only Process.drift_density
end TetraStereo.Engine.RingSaddle.Wiener
