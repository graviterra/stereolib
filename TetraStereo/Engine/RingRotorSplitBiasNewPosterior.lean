import TetraStereo.Engine.RingRotorSplitBiasNewLabel

/-! # Regeneration from a finite likelihood partition -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
variable [IsProbabilityMeasure μ] {δ ε : ℝ}

def cell (P : Process μ ℱ B) (ε : ℝ) (i : Tag ε) : Set RangeData :=
  mark P ε ⁻¹' {i}

omit [IsProbabilityMeasure μ] in
theorem cell_meas (P : Process μ ℱ B) (ε : ℝ) (i : Tag ε) : MeasurableSet (cell P ε i) :=
  mark_meas P ε (measurableSet_singleton _)

def regen (P : Process μ ℱ B) (ε : ℝ) (i : Tag ε) : Measure RangeData :=
  if P.curveLaw 1 (cell P ε i) = 0 then P.curveLaw 1 else cond (P.curveLaw 1) (cell P ε i)

instance regen_prob (P : Process μ ℱ B) (ε : ℝ) (i : Tag ε) :
    IsProbabilityMeasure (regen P ε i) := by
  unfold regen
  split_ifs with h
  · infer_instance
  exact cond_isProbabilityMeasure h

theorem regen_mass (P : Process μ ℱ B) (ε : ℝ) (i : Tag ε) (E : Set RangeData) :
    (P.curveLaw 1).real (cell P ε i) * (regen P ε i).real E =
      (P.curveLaw 1).real (cell P ε i ∩ E) := by
  unfold regen
  split_ifs with h
  · simp [measureReal_def,h,measure_mono_null inter_subset_left h]
  rw [mul_comm,measureReal_def,measureReal_def,measureReal_def,
    ← ENNReal.toReal_mul,cond_mul_eq_inter (cell_meas ..)]

theorem cell_mass (P : Process μ ℱ B) (he : 0 < ε) (i : Tag ε) (k : Bin ε)
    {S : Set RangeData} (hs : MeasurableSet S) (h : S ⊆ cell P ε i) :
    let z := left ε (i k)
    (P.curveLaw 1).real S * z ≤ (P.curveLaw (grid ε k)).real S ∧
      (P.curveLaw (grid ε k)).real S ≤ (P.curveLaw 1).real S * (z+ε) := by
  intro z
  have hg := grid_mem he k
  have hb : ∀ᵐ a ∂(P.curveLaw 1).restrict S, z ≤ weight P (grid ε k) a ∧
      weight P (grid ε k) a ≤ z + ε := by
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (weight_le P hg)] with a ha h₂
    have hh := bin_close he (x := weight P (grid ε k) a) ⟨ENNReal.toReal_nonneg,h₂⟩
    have hi : mark P ε a = i := h ha
    unfold z
    rw [← hi]
    exact hh
  have hi : Integrable (weight P (grid ε k)) ((P.curveLaw 1).restrict S) :=
    Measure.integrable_toReal_rnDeriv.integrableOn
  have h₁ := integral_mono_ae (integrable_const z) hi (hb.mono fun _ hh => hh.1)
  have h₂ := integral_mono_ae hi (integrable_const (z+ε)) (hb.mono fun _ hh => hh.2)
  unfold weight at h₁ h₂
  rw [setIntegral_const,smul_eq_mul,Measure.setIntegral_toReal_rnDeriv
    (P.curve_ac one_pos (one_pos.trans_le hg.1))] at h₁ h₂
  exact ⟨h₁,h₂⟩

assert_kernel_only regen_mass
assert_kernel_only cell_mass
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
