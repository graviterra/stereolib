import TetraStereo.Engine.RingRotorSplitWienerTest

/-!
# Joint law of the earlier extremum and terminal orientation
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c d : ℝ}

theorem Process.sample_split (H : Process μ ℱ B) (u : ℝ) (hu : 0 ≤ u) :
    μ.restrict (finishUp B 1) (sampleEarly B ⁻¹' Ioi u) =
      μ.restrict (finishUp B 1)ᶜ (sampleEarly B ⁻¹' Ioi u) := by
  let E (n : ℕ) := {ω | u < time B (cutLevel n) ω}
  let A (n : ℕ) := after B (cutLevel n) ∩ E n
  have hm (n : ℕ) : Test H u (A n) :=
    ⟨(H.after_meas (level_mem n)).inter (H.time_meas _ measurableSet_Ioi),
      _,_,(level_mem n).1,le_rfl,(level_mem n).2,EventuallyEq.rfl⟩
  have he : (sampleEarly B ⁻¹' Ioi u : Set Ω) =ᵐ[μ] (⋃ n, A n : Set Ω) := by
    filter_upwards [H.path] with ω hp
    change (u < sampleEarly B ω) = (ω ∈ ⋃ n, A n)
    have hb : BddAbove (range (fun n => (after B (cutLevel n)).indicator
        (time B (cutLevel n)) ω)) := by
      refine ⟨time B 1 ω,?_⟩
      rintro _ ⟨n,rfl⟩
      simp only [indicator]
      split
      · exact hp.hit_mono (level_mem n).2.le
      · exact hp.hit_nonneg _
    rw [sampleEarly,lt_ciSup_iff hb,mem_iUnion]
    apply propext
    apply exists_congr
    intro n
    by_cases hw : ω ∈ after B (cutLevel n) <;> simp [indicator,hw,A,E,hu.not_gt]
  exact (measure_congr (ae_restrict_of_ae he)).trans
    ((Test.union A hm).trans (measure_congr (ae_restrict_of_ae he)).symm)

theorem Process.early_split_law (H : Process μ ℱ B) :
    (μ.restrict (finishUp B 1)).map (unitEarlier B) =
      (μ.restrict (finishUp B 1)ᶜ).map (unitEarlier B) := by
  rw [← Measure.map_congr (ae_restrict_of_ae H.early_ae),
    ← Measure.map_congr (ae_restrict_of_ae H.early_ae)]
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply H.sampleEarly_meas measurableSet_Iic,
    Measure.map_apply H.sampleEarly_meas measurableSet_Iic]
  rcases le_or_gt 0 u with hu|hu
  · have hv : μ (finishUp B 1) = μ (finishUp B 1)ᶜ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        ((H.half zero_lt_one).1.trans (H.half zero_lt_one).2.symm)
    rw [← compl_Ioi,preimage_compl,
      measure_compl (H.sampleEarly_meas measurableSet_Ioi) (measure_ne_top _ _),
      measure_compl (H.sampleEarly_meas measurableSet_Ioi) (measure_ne_top _ _),
      H.sample_split u hu,Measure.restrict_apply_univ,Measure.restrict_apply_univ,hv]
  · have h₁ (S : Set Ω) : μ.restrict S (sampleEarly B ⁻¹' Iic u) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_restrict_of_ae H.read_early] with ω hw
      exact (hu.trans_le (hw.2.trans_eq hw.1.symm)).not_ge
    rw [h₁,h₁]

assert_kernel_only Process.early_split_law
end TetraStereo.Engine.RingSaddle.Wiener
