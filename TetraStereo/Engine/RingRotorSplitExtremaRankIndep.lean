import TetraStereo.Engine.RingRotorSplitWienerProcess

/-! # Lifting the conditional rectangle law to independence -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set ProbabilityTheory MeasurableSpace
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} {U V : Ω → ℝ}

/-- Complete the measure for the π-system argument. The conclusion is about
the original measure and the original functions, with no version changes. -/
theorem rank_indep (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) (hG : G ≤ m)
    (h : ∀ A, MeasurableSet[G] A → ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T →
      μ.real ((A ∩ U ⁻¹' S) ∩ V ⁻¹' T) = μ.real (A ∩ U ⁻¹' S) * μ.real (V ⁻¹' T)) :
    Indep (G ⊔ MeasurableSpace.comap U inferInstance) (MeasurableSpace.comap V inferInstance) μ := by
  let p : Set (Set Ω) := {E | ∃ A, MeasurableSet[G] A ∧
    ∃ S : Set ℝ, MeasurableSet S ∧ E = A ∩ U ⁻¹' S}
  let q : Set (Set Ω) := {E | MeasurableSet[MeasurableSpace.comap V inferInstance] E}
  have hpi : IsPiSystem p := by
    rintro _ ⟨A,ha,S,hs,rfl⟩ _ ⟨D,hd,R,hr,rfl⟩ _
    exact ⟨A ∩ D,ha.inter hd,S ∩ R,hs.inter hr,by rw [preimage_inter]; grind⟩
  have hqi : IsPiSystem q := @isPiSystem_measurableSet Ω (MeasurableSpace.comap V inferInstance)
  have hp : G ⊔ MeasurableSpace.comap U inferInstance ≤ generateFrom p := by
    apply sup_le
    · intro A ha
      exact measurableSet_generateFrom ⟨A,ha,univ,MeasurableSet.univ,by simp⟩
    · rintro _ ⟨S,hs,rfl⟩
      exact measurableSet_generateFrom ⟨univ,MeasurableSet.univ,S,hs,by simp⟩
  have hn : IndepSets p q μ.completion := by
    rw [IndepSets_iff]
    rintro _ _ ⟨A,ha,S,hs,rfl⟩ ⟨T,ht,rfl⟩
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp
    rw [ENNReal.toReal_mul]
    exact h _ ha _ _ hs ht
  letI : IsProbabilityMeasure μ.completion := ⟨by rw [Measure.completion_apply,measure_univ]⟩
  letI : MeasurableSpace Ω := m
  have hP : ∀ E ∈ p, NullMeasurableSet E μ := by
    rintro _ ⟨A,ha,S,hs,rfl⟩
    exact (hG A ha).nullMeasurableSet.inter (hU.nullMeasurable hs)
  have hQ : ∀ E ∈ q, NullMeasurableSet E μ := by
    rintro _ ⟨T,ht,rfl⟩
    exact hV.nullMeasurable ht
  have he := hn.indep' hP hQ hpi hqi
  rw [Indep_iff] at he ⊢
  exact fun A D ha hd => he A D (hp _ ha) (measurableSet_generateFrom hd)

assert_kernel_only rank_indep
end TetraStereo.Engine.RingSaddle.Wiener
end
