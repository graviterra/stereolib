import TetraStereo.Engine.RingRotorSplitResponseMapping

/-! # Event probabilities from a varying binary readout -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
namespace TetraStereo.Engine.RingSaddle.Response

variable {Ω Ω' E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x : ℕ → Ω → E} {x' : Ω' → E} {A_n : ℕ → Set Ω} {A : Set Ω'}

theorem decision_limit (hm : ∀ n, AEMeasurable (x n) μ) (hm' : AEMeasurable x' ν)
    (hx : Tendsto (β := ProbabilityMeasure E)
      (fun n => ⟨μ.map (x n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map x', Measure.isProbabilityMeasure_map hm'⟩))
    (ha : ∀ n, MeasurableSet (A_n n)) (ha' : MeasurableSet A)
    (h : ∀ᵐ ω' ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω')) →
      ∀ᶠ i in atTop, w i ∈ A_n (n i) ↔ ω' ∈ A) :
    Tendsto (fun n => μ.real (A_n n)) atTop (𝓝 (ν.real A)) := by
  have h1 : limsup (fun n => μ.real (A_n n)) atTop ≤ ν.real A := by
    apply event_bound hm hm' hx
    filter_upwards [h] with ω hw
    intro n hn w ht hf
    obtain ⟨i,hi⟩ := (hw _ hn w ht).exists
    exact hi.mp (hf i)
  have h2 : limsup (fun n => μ.real (A_n n)ᶜ) atTop ≤ ν.real Aᶜ := by
    apply event_bound (A_n := fun n => (A_n n)ᶜ) hm hm' hx
    filter_upwards [h] with ω hw
    intro n hn w ht hf
    obtain ⟨i,hi⟩ := (hw _ hn w ht).exists
    exact fun he => hf i (hi.mpr he)
  apply tendsto_order.2
  constructor
  · intro b hb
    have h' : ν.real Aᶜ < 1-b := by rw [probReal_compl_eq_one_sub ha']; linarith
    filter_upwards [eventually_lt_of_limsup_lt (h2.trans_lt h')
      ⟨1,show ∀ᶠ n in atTop, μ.real (A_n n)ᶜ ≤ 1 from Eventually.of_forall fun _ => measureReal_le_one⟩] with n hn
    rw [probReal_compl_eq_one_sub (ha n)] at hn
    linarith
  · intro b hb
    exact eventually_lt_of_limsup_lt (h1.trans_lt hb)
      ⟨1,show ∀ᶠ n in atTop, μ.real (A_n n) ≤ 1 from Eventually.of_forall fun _ => measureReal_le_one⟩

assert_kernel_only decision_limit
end TetraStereo.Engine.RingSaddle.Response
