import TetraStereo.Engine.RingRotorSplitWidthSeries
import TetraStereo.Engine.RingRotorSplitStorageUnlimited

/-! # A simultaneous storage phase transition for the actual reported laws -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K c : ℝ}

open Split Split.Storage

/-- Time index zero in X corresponds to the first ratio after launch.
For every realized clock in one probability-one set, all compatible
schedules, mesh parameters and mixed sensors obey the classification.
The law comparison concerns the bath and sensor, conditional on the clock. -/
theorem WalkLaw.reporting (h : WalkLaw μ X K) (hK : 0 < K) (ι : Type*) [Fintype ι] :
    ∀ᵐ ω ∂μ, ∀ (S : Schedule ι), CompactSteps S →
      (∀ i, S.a (i+1) / S.b (i+1) = exp (X i ω)) →
      ∀ (L : ℝ≥0), (∀ n, AntilipschitzWith L (frame S n)) →
      (∀ n, Function.Surjective (frame S n)) →
      ∀ (D : Device ι) (W : ℝ), (∀ n, D.radius n ≤ W) →
      ∀ u v : Phase ι,
      (¬ Summable (fun n => scale S (n+1)^2)) ∧
      (∀ (m : ℕ → ℝ) (s : ℝ), Power.Size m s → 0 ≤ s →
        (∀ n, D.mesh n = m (n+1)) → Class (D.law S u) (D.law S v)) ∧
      (∀ c γ : ℝ, 0 < c → (∀ n, D.mesh n = exp (-c*((n:ℝ)+1)^γ)) →
        (Class (D.law S u) (D.law S v) ↔ γ ≤ 1/2 ∨ mid S 0 u = mid S 0 v)) := by
  filter_upwards [h.series hK ι] with ω hω S H ht L hl ho D W hw u v
  obtain ⟨he,hf,hp⟩ := hω S H ht
  refine ⟨he,?_,?_⟩
  · intro m s hm hs hd
    apply D.unlimited H hl ho hw
    simpa only [hd] using hp m s hm hs
  · intro c γ hc hd
    have hh : Summable (fun n => D.mesh n / |scale S (n+1)|) ↔ 1/2 < γ := by
      simpa only [hd] using hf c γ hc
    rcases le_or_gt γ (1/2) with hγ|hγ
    · exact iff_of_true (D.unlimited H hl ho hw u v (mt hh.mp (not_lt.mpr hγ))) (.inl hγ)
    rw [or_iff_right (not_le.mpr hγ)]
    exact ⟨fun heq => (D.comparison H he (hh.mpr hγ) u v).1.mp heq.1,
      fun hm => D.equal_level H.regular u v hm⟩

assert_kernel_only WalkLaw.reporting
end TetraStereo.Engine.RingSaddle.Width
