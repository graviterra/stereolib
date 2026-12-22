import TetraStereo.Engine.RingRotorSplitPoissonBias
import TetraStereo.Engine.RingRotorSplitExtremaTransfer

/-!
# A single curve-measurable sign decision for all positive magnitudes
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open SplitTime

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c : ℝ}

theorem Process.curve_sign_decision (P : Process μ ℱ B) (hc : 0 < c) :
    ∃ E : Set Ω, MeasurableSet[curveData B c] E ∧ E =ᵐ[μ] finishUp B c ∧
      ∀ k > 0, let R := signRisk (stoppedTilt B k c μ) (stoppedTilt B (-k) c μ)
      R (E.indicator 1) = signError (2*k*c) ∧
        ∀ p : Ω → ℝ, Measurable p → (∀ ω, p ω ∈ Icc (0:ℝ) 1) →
          signError (2*k*c) ≤ R p := by
  obtain ⟨G,_,hG,h⟩ := P.common_event
  obtain ⟨E,hE,hEq⟩ := (h c hc).ge ((Subtype.val : G → Ω) ⁻¹' endingHigh B c)
    ⟨endingHigh B c,endingHigh_data B c,rfl⟩
  have ha : E =ᵐ[μ] finishUp B c := by
    filter_upwards [hG] with ω hw
    apply propext
    have hh : ω ∈ E ↔ ω ∈ endingHigh B c := Set.ext_iff.mp hEq ⟨ω,hw⟩
    apply hh.trans
    change 2 * Extrema.mark (track B ω) c - 1 = 1 ↔ Extrema.mark (track B ω) c = 1
    constructor <;> intro he <;> linarith
  refine ⟨E,hE,ha,?_⟩
  intro k hk R
  have he : MeasurableSet E := P.history_sub c _ (P.curve_le_history c _ hE)
  have hm (b : ℝ) : E =ᵐ[stoppedTilt B b c μ] finishUp B c :=
    (withDensity_absolutelyContinuous _ _).ae_le ha
  have hl : (stoppedTilt B k c μ).real Eᶜ = signError (2*k*c) := by
    rw [measureReal_congr (hm k).compl,P.tilt_down hc hk.ne']
  have hr : (stoppedTilt B (-k) c μ).real E = signError (2*k*c) := by
    rw [measureReal_congr (hm (-k)),P.tilt_up_negative hc hk.ne']
  exact ⟨(reflected_risk he (hl.trans hr.symm)).trans hl,(P.sign_decision hc hk).2⟩

assert_kernel_only Process.curve_sign_decision
end TetraStereo.Engine.RingSaddle.Wiener
end
