import TetraStereo.Engine.RingRotorSplitDepthNewEarlier
import TetraStereo.Engine.RingRotorSplitExitIID

/-! # The online and opposite-record conclusions directly for iid log ratios -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ] {β : ℝ}

theorem online_iid
    (had : ∀ n, Measurable[ℱ (n+1)] (X n)) (hi : iIndepFun X μ)
    (hf : ∀ n, ∀ Y : Ω → ℝ, Measurable[ℱ n] Y → IndepFun Y (X n) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hb : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ) :
    Online μ ℱ X K (variance (X 0) μ) := by
  have hm (n : ℕ) : Measurable (X n) := (had n).mono (ℱ.le _) le_rfl
  refine ⟨of_iid hm hi hid hb hz hv,had,hf,?_⟩
  intro i
  rw [← (hid i).variance_eq,variance_eq_integral (hm i).aemeasurable,
    (hid i).integral_eq,hz]
  simp

/-- The cost conclusions established without a functional limit theorem.
The universal lower bound applies even after truncation at ceil(L^3). -/
theorem costs_iid
    (had : ∀ n, Measurable[ℱ (n+1)] (X n)) (hi : iIndepFun X μ)
    (hf : ∀ n, ∀ Y : Ω → ℝ, Measurable[ℱ n] Y → IndepFun Y (X n) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hk : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    let v := variance (X 0) μ
    (∀ L, Rule ℱ (firstCert X a β L)) ∧
    (∀ L, failure X a β (firstCert X a β) L = ∅) ∧
    Tendsto (mean μ v (firstCert X a β)) atTop (𝓝 (1/2)) ∧
    Tendsto (mean μ v (both X a β)) atTop (𝓝 (1/2)) ∧
    Tendsto (mean μ v (later X a β)) atTop (𝓝 (1/2)) ∧
    Tendsto (discrepancy μ X a β v) atTop (𝓝 0) ∧
    ∀ W : ℝ → Ω → ℕ, (∀ L, Rule ℱ (W L)) →
      Tendsto (fun L => μ.real (failure X a β W L)) atTop (𝓝 0) →
      ∀ b : ℝ, b < 1/2 → ∀ᶠ L in atTop, b < units μ v W L := by
  have H := online_iid had hi hf hid hk hz hv
  exact ⟨H.online_cert ha ha' hb',no_failure X ha ha' hb',H.cert_mean ha ha' hb hb',
    H.both_mean ha ha' hb hb',H.later_mean ha ha' hb hb',H.opposite ha ha' hb hb',
    fun _ hw he _ h => H.reliable_truncated ha ha' hb hw he h⟩

assert_kernel_only costs_iid
end TetraStereo.Engine.RingSaddle.Depth
