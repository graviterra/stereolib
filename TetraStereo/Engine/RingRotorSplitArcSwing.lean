import TetraStereo.Engine.RingRotorSplitArcTouch

/-!
# A zero of the velocity error produces both signs locally

The exceptional set is removed for all real roots simultaneously,
including roots selected after observing the innovations.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral.Experiment
open MeasureTheory ProbabilityTheory Set Filter Launch Launch.FiniteShift
variable {ι : Type} [Fintype ι] (E : Experiment ι)

/-- Hitting anywhere in an open interval is measurable. -/
theorem hit_measurable (s t : ℝ) :
    MeasurableSet {w | ∃ x ∈ Ioo s t, E.Z x w = 0} := by
  let J (a b : ℚ) := {w | s < (a:ℝ) ∧ (b:ℝ) < t ∧
    ∃ x ∈ Icc (a:ℝ) (b:ℝ), E.Z x w = 0}
  have he : {w | ∃ x ∈ Ioo s t, E.Z x w = 0} = ⋃ a : ℚ, ⋃ b : ℚ, J a b := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion,J]
    constructor
    · rintro ⟨x,⟨ha,hb⟩,hz⟩
      obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn ha
      obtain ⟨b,h₃,h₄⟩ := exists_rat_btwn hb
      exact ⟨a,b,h₁,h₄,x,⟨h₂.le,h₃.le⟩,hz⟩
    · rintro ⟨a,b,h₁,h₂,x,⟨h₃,h₄⟩,hz⟩
      exact ⟨x,⟨h₁.trans_le h₃,h₄.trans_lt h₂⟩,hz⟩
  rw [he]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  by_cases h : s < (a:ℝ)
  · by_cases h' : (b:ℝ) < t
    · simpa only [J,h,h',true_and] using
        (E.hit_closed (Icc (a:ℝ) (b:ℝ)) isCompact_Icc).measurableSet
    · simp [J,h']
  · simp [J,h]

theorem signed (b : ℝ) (hb : b ≠ 0) :
    ∀ᵐ w ∂standard (ι ⊕ ι), ∀ s x t : ℝ, s < x → x < t → E.Z x w = 0 →
      ∃ y ∈ Ioo s t, b * E.Z y w < 0 := by
  have h (a c : ℚ) : ∀ᵐ w ∂standard (ι ⊕ ι),
      ¬((∃ x ∈ Icc (a:ℝ) (c:ℝ), E.Z x w = 0) ∧
        (∀ x ∈ Icc (a:ℝ) (c:ℝ), 0 ≤ b * E.Z x w)) := by
    rw [ae_iff]
    simp only [not_not]
    exact E.touch_null _ isCompact_Icc b hb
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (h a))] with w hw
  intro s x t hs ht hz
  obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn hs
  obtain ⟨c,h₃,h₄⟩ := exists_rat_btwn ht
  by_contra! hn
  exact hw a c ⟨⟨x,⟨h₂.le,h₃.le⟩,hz⟩,
    fun y hy => hn y ⟨h₁.trans_le hy.1,hy.2.trans_lt h₄⟩⟩

theorem crosses (s : ℝ) :
    ∀ᵐ w ∂standard (ι ⊕ ι), E.Z s w ≠ 0 ∧
      ∀ a b : ℝ, (∃ x ∈ Ioo a b, E.Z x w = 0) ↔
        ∃ y ∈ Ioo a b, ∃ z ∈ Ioo a b, E.Z y w < 0 ∧ 0 < E.Z z w := by
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  have hz : ∀ᵐ w ∂standard (ι ⊕ ι), E.Z s w ≠ 0 := by
    have h : standard (ι ⊕ ι) ((E.Z s) ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply (E.measurable_Z s) (measurableSet_singleton _), E.Z_law]
      exact measure_singleton _
    rw [ae_iff]
    simpa only [not_not, Set.preimage, Set.mem_singleton_iff] using h
  filter_upwards [hz,E.signed 1 one_ne_zero,E.signed (-1) (by norm_num)] with w hw hn hp
  refine ⟨hw,fun a b => ⟨?_,?_⟩⟩
  · rintro ⟨x,⟨ha,hb⟩,hz'⟩
    obtain ⟨y,hy,hy'⟩ := hn a x b ha hb hz'
    obtain ⟨z,hz,hz'⟩ := hp a x b ha hb hz'
    exact ⟨y,hy,z,hz,by simpa using hy',by simpa using hz'⟩
  · rintro ⟨y,hy,z,hz,hn',hp'⟩
    rcases le_total y z with h|h
    · obtain ⟨x,hx,hh⟩ := intermediate_value_Ioo h (E.Z_continuous w).continuousOn
        (show (0 : ℝ) ∈ Ioo (E.Z y w) (E.Z z w) from ⟨hn',hp'⟩)
      exact ⟨x,⟨hy.1.trans hx.1,hx.2.trans hz.2⟩,hh⟩
    · obtain ⟨x,hx,hh⟩ := intermediate_value_Ioo' h (E.Z_continuous w).continuousOn
        (show (0 : ℝ) ∈ Ioo (E.Z y w) (E.Z z w) from ⟨hn',hp'⟩)
      exact ⟨x,⟨hz.1.trans hx.1,hx.2.trans hy.2⟩,hh⟩

assert_kernel_only hit_measurable
assert_kernel_only crosses
end TetraStereo.Engine.RingSaddle.Spectral.Experiment
