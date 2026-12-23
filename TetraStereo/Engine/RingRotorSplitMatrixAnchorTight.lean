import TetraStereo.Engine.RingRotorSplitNoise
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Joint weak convergence by fixed normal marginals and linear projections -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor

open Launch (normal)
variable {ι : Type} [Fintype ι]

theorem compact (P : ℕ → ProbabilityMeasure (ι → ℝ))
    (hm : ∀ n i, (P n : Measure (ι → ℝ)).map (Function.eval i) = normal) :
    IsCompact (closure (range P)) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let C : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞) + 1
  have hc : C ≠ ∞ := by simp [C]
  have hp : C ≠ 0 := by simp [C]
  obtain ⟨K,hK,hb⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := normal)) (ε/C) (ENNReal.div_pos hε.ne' hc)
  refine ⟨univ.pi (fun _ : ι => K),isCompact_univ_pi (fun _ => hK),?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  have he : (univ.pi fun _ : ι => K)ᶜ ⊆ ⋃ i : ι, Function.eval i ⁻¹' Kᶜ := by
    intro x hx
    simp only [mem_compl_iff,mem_univ_pi] at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact mem_iUnion.mpr ⟨i,hi⟩
  refine (measure_mono he).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (g := fun _ => ε/C) ?_).trans ?_
  · intro i _
    rw [← Measure.map_apply (measurable_pi_apply i) hK.measurableSet.compl, hm]
    exact hb _ (mem_singleton _)
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_left (show (Fintype.card ι : ℝ≥0∞) ≤ C from le_self_add) (ε/C)).trans
      (ENNReal.mul_div_cancel hp hc).le

theorem weak (P : ℕ → ProbabilityMeasure (ι → ℝ)) (Q : ProbabilityMeasure (ι → ℝ))
    (hm : ∀ n i, (P n : Measure (ι → ℝ)).map (Function.eval i) = normal)
    (h : ∀ L : StrongDual ℝ (ι → ℝ), Tendsto
      (fun n => charFunDual (P n : Measure (ι → ℝ)) L) atTop
      (𝓝 (charFunDual (Q : Measure (ι → ℝ)) L))) :
    Tendsto P atTop (𝓝 Q) := by
  refine tendsto_of_subseq_tendsto fun f hf => ?_
  obtain ⟨R,_,g,hg,ht⟩ := (compact P hm).isSeqCompact
    (fun n => subset_closure (mem_range_self (f := P) (f n)))
  have he : (R : Measure (ι → ℝ)) = Q := by
    apply Measure.ext_of_charFunDual
    funext L
    exact tendsto_nhds_unique
      ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
        (BoundedContinuousFunction.probCharDual L)) ((h L).comp (hf.comp hg.tendsto_atTop))
  have hr : R = Q := Subtype.ext he
  exact ⟨g,hr ▸ ht⟩

assert_kernel_only compact
assert_kernel_only weak
end TetraStereo.Engine.RingSaddle.Vary.Anchor
