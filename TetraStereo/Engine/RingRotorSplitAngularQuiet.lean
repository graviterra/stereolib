import TetraStereo.Engine.RingRotorSplitAngularLow

/-! # Vanishing total angular length on a compact interval of steady levels -/
set_option autoImplicit false
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock
variable {K : ℕ → Curve} {L C : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v δ : ℝ} {f : ℝ → ℝ}

def lengthLimit (K : ℕ → Curve) (L : ℕ → ℝ) (l h : ℝ) (k : ℕ) :=
  Tendsto (fun n => ∫ x in l*L n..h*L n, angular (K n) x) atTop (𝓝 ((k:ℝ)/2))

theorem quiet_length (ha : 0 < α) (ht : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (hl : l ≤ h) (hr : ∀ z ∈ Icc l h, SteadyAt f z) :
    lengthLimit (response ha S N) L l h 0 := by
  let X := Icc l h
  unfold lengthLimit
  rw [Nat.cast_zero,zero_div,Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (h-l+1)
  have hd : 0 < δ := div_pos he (by linarith)
  choose U hu ho hv using fun z : X => (hr z z.2).slow ha ht hf hN hd
  have cov : X ⊆ ⋃ i, U i := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hu _⟩
  obtain ⟨A,hA⟩ := isCompact_Icc.elim_finite_subcover U ho cov
  have hh := (eventually_all_finite A.finite_toSet).mpr (fun i _ => hv i)
  filter_upwards [hh] with n hn
  have hp := ht.scale n
  have ho' := mul_le_mul_of_nonneg_right hl hp.le
  rw [dist_zero_right]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ/L n) ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr ho'),← sub_mul,show δ/L n*((h-l)*L n) = δ*(h-l) by
      field_simp]
    have hδ : δ*(h-l+1) = ε := div_mul_cancel₀ _ (by linarith : h-l+1 ≠ 0)
    linarith
  intro x hx
  rw [uIoc_of_le ho'] at hx
  have hy : x/L n ∈ X :=
    ⟨(le_div_iff₀ hp).mpr hx.1.le,(div_le_iff₀ hp).mpr hx.2⟩
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hA hy)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  have ht' := hn z i _ hi
  rw [div_mul_cancel₀ _ hp.ne',mul_comm] at ht'
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold angular; positivity)]
  exact (le_div_iff₀ hp).mpr ht'.le

assert_kernel_only quiet_length
end TetraStereo.Engine.RingSaddle.Profile.Block
