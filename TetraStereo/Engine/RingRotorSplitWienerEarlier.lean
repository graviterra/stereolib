import TetraStereo.Engine.RingRotorSplitWienerRead

/-!
# The earlier time has the law of the time at an independent uniform level
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ}

theorem Process.early_tail (H : Process μ ℱ B) (u : ℝ) (hu : 0 ≤ u) :
    μ (sampleEarly B ⁻¹' Ioi u) = reference μ (sampleIndependent B ⁻¹' Ioi u) := by
  let E (n : ℕ) := {ω | u < time B (cutLevel n) ω}
  let A (n : ℕ) := after B (cutLevel n) ∩ E n
  let C (n : ℕ) := Ioc (cutLevel n) 1 ×ˢ E n
  have hm (n : ℕ) : Match H (A n) (C n) := by
    have he : MeasurableSet[H.history (cutLevel n)] (E n) := H.time_seen _ measurableSet_Ioi
    have hes := H.history_sub _ _ he
    exact ⟨(H.after_meas (level_mem n)).inter hes,measurableSet_Ioc.prod hes,
      cutLevel n,level_mem n,E n,he,EventuallyEq.rfl,rfl⟩
  refine (measure_congr ?_).trans ((Match.union A C hm).trans (measure_congr ?_).symm)
  · filter_upwards [H.path] with ω hp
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
  · have hh : ∀ᵐ p ∂reference μ, Extrema.Path (track B p.2) :=
      Measure.quasiMeasurePreserving_snd.ae H.path
    filter_upwards [hh] with p hp
    change (u < sampleIndependent B p) = (p ∈ ⋃ n, C n)
    have hb : BddAbove (range (fun n => {z : ℝ × Ω | z.1 ∈ Ioc (cutLevel n) 1}.indicator
        (fun z => time B (cutLevel n) z.2) p)) := by
      refine ⟨time B 1 p.2,?_⟩
      rintro _ ⟨n,rfl⟩
      simp only [indicator]
      split
      · exact hp.hit_mono (level_mem n).2.le
      · exact hp.hit_nonneg _
    rw [sampleIndependent,lt_ciSup_iff hb,mem_iUnion]
    apply propext
    apply exists_congr
    intro n
    simp only [indicator,mem_setOf_eq,C,E,mem_prod]
    split <;> simp_all only [true_and,false_and,hu.not_gt]


theorem Process.early_ae (H : Process μ ℱ B) :
    sampleEarly B =ᵐ[μ] unitEarlier B :=
  H.read_early.mono (fun _ hw => hw.1)

theorem Process.early_meas (H : Process μ ℱ B) : AEMeasurable (unitEarlier B) μ :=
  H.sampleEarly_meas.aemeasurable.congr H.early_ae

theorem Process.independent_ae (H : Process μ ℱ B) :
    sampleIndependent B =ᵐ[reference μ] fun p => time B p.1 p.2 := by
  have hh : ∀ᵐ p ∂reference μ, Extrema.Path (track B p.2) :=
    Measure.quasiMeasurePreserving_snd.ae H.path
  have hr : ∀ᵐ p ∂reference μ, p.1 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hh,hr] with p hp hx
  exact read_independent hp hx

theorem Process.early_law (H : Process μ ℱ B) :
    μ.map (unitEarlier B) = (reference μ).map (fun p => time B p.1 p.2) := by
  rw [← Measure.map_congr H.early_ae,← Measure.map_congr H.independent_ae]
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply H.sampleEarly_meas measurableSet_Iic,
    Measure.map_apply H.sampleIndependent_meas measurableSet_Iic]
  rcases le_or_gt 0 u with hu|hu
  · have hv : reference μ univ = 1 := by
      rw [reference,← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
        Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,measure_univ,one_mul]
    rw [← compl_Ioi,preimage_compl,preimage_compl,
      measure_compl (H.sampleEarly_meas measurableSet_Ioi) (measure_ne_top _ _),
      measure_compl (H.sampleIndependent_meas measurableSet_Ioi) (measure_ne_top _ _),
      H.early_tail u hu,hv,measure_univ]
  · have h₁ : μ (sampleEarly B ⁻¹' Iic u) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [H.read_early] with ω hw
      exact (hu.trans_le (hw.2.trans_eq hw.1.symm)).not_ge
    rw [h₁]
    symm
    apply measure_eq_zero_iff_ae_notMem.mpr
    have hh : ∀ᵐ p ∂reference μ, Extrema.Path (track B p.2) :=
      Measure.quasiMeasurePreserving_snd.ae H.path
    filter_upwards [hh,H.independent_ae] with p hp he
    exact (hu.trans_le ((hp.hit_nonneg _).trans_eq he.symm)).not_ge

assert_kernel_only Process.early_law
end TetraStereo.Engine.RingSaddle.Wiener
