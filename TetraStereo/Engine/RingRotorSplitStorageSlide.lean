import TetraStereo.Engine.RingRotorSplitStorageMoves

/-! # A bounded change of a true position realizes any prescribed level shift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open scoped NNReal
variable {ι : Type*} [Fintype ι] {S : Schedule ι} {L : NNReal}

lemma slide (H : CompactSteps S) (j : ℕ) (hl : AntilipschitzWith L (frame S j))
    (ho : Function.Surjective (frame S j)) (d : ι → ℝ) :
    ∃ f, Admissible (white ι) univ f ∧ ∀ x,
      term S j x - term S j (f x) = d ∧
      ‖x - f x‖ ≤ L * (|scale S (j+1)| * ‖d‖) := by
  let F := frame S j
  have hm : LipschitzWith ⟨H.hi,H.hhi.le⟩ F :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]
      exact H.lip j x y
  let e := Equiv.ofBijective F ⟨hl.injective,ho⟩
  let G := e.symm
  have hr : Function.RightInverse G F := e.apply_symm_apply
  have hg := hl.to_rightInverse hr
  have hi := hm.to_rightInverse hr
  have hc : Class (volume.map G) volume := bilip hg hi e.symm.surjective
  let a := -(scale S (j+1) • d)
  let f := fun x => G (a + F x)
  have ha : Measurable (a + ·) := by fun_prop
  have ht : (volume : Measure (ι → ℝ)).map (a + ·) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self _
  have hu : (volume : Measure (ι → ℝ)).map (G ∘ (a+·)) ≪ white ι := by
    rw [← Measure.map_map hg.continuous.measurable ha,ht]
    exact hc.1.trans white_volume.2
  have hx := hg.continuous.measurable.comp ha
  refine ⟨f,⟨MeasurableSet.univ,hx.comp hm.continuous.measurable,?_⟩,?_⟩
  · intro P hp
    have hy := ae_of_ae_map hx.aemeasurable (hp.filter_mono hu.ae_le)
    have hz := (white_volume.push hm.continuous.measurable).via (bilip hm hl ho)
    exact (ae_of_ae_map hm.continuous.measurable.aemeasurable (hy.filter_mono hz.1.ae_le)).mono
      fun x h _ => h
  · intro x
    have he : F x - F (f x) = scale S (j+1) • d := by
      unfold f
      rw [hr _]
      unfold a
      abel
    constructor
    · funext i
      simp only [Pi.sub_apply,term,← sub_div]
      have h := congrFun he i
      simp only [Pi.sub_apply,F,Pi.smul_apply,smul_eq_mul] at h
      rw [h,mul_div_cancel_left₀ _ (scale_ne S (fun j => (H.step j).ne') _)]
    · have hy : dist x (f x) ≤ L * dist (F x) (F (f x)) :=
        (antilipschitzWith_iff_le_mul_dist.mp hl) x (f x)
      rwa [dist_eq_norm,dist_eq_norm,he,norm_smul,Real.norm_eq_abs] at hy

assert_kernel_only slide

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
