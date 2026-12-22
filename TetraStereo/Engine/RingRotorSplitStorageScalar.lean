import TetraStereo.Engine.RingRotorSplitStorageOscillation

/-! # Every smaller scalar displacement occurs in one reporting cell -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] [Unique ι] {S : Schedule ι} (D : Device ι)
variable (H : CompactSteps S) {n : ℕ} {x : ι → ℝ}

lemma single_norm (x : ι → ℝ) : ‖x‖ = |x default| := by
  refine le_antisymm ?_ (norm_le_pi_norm x default)
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  rw [Unique.eq_default i,Real.norm_eq_abs]

theorem scalar_row (hx : ‖x‖ < D.oscillation H n) :
    x ∈ (D.cells H.opened).row n := by
  unfold oscillation at hx
  obtain ⟨_,⟨y,hy,rfl⟩,ht⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨0,D.row_zero H n⟩) hx
  obtain ⟨r,a,b,ha,hb,rfl⟩ := hy
  have hc : Convex ℝ (D.cell n r) := by
    unfold cell
    split
    · exact convex_singleton _
    split
    · exact convex_ball _ _
    · exact convex_empty
  have hl : LipschitzWith ⟨H.hi,H.hhi.le⟩ (frame S n) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm,dist_eq_norm]
      exact H.lip n _ _
  let f := fun z => ‖term S n z - term S n b‖
  have hf : Continuous f := by
    have hf' : Continuous (term S n) := continuous_pi fun i =>
      ((continuous_apply i).comp hl.continuous).div_const _
    exact (hf'.sub continuous_const).norm
  have hg : ‖x‖ ∈ Icc (f b) (f a) := ⟨by simp [f],ht.le⟩
  obtain ⟨z,hz,he⟩ := hc.isPreconnected.intermediate_value hb ha hf.continuousOn hg
  unfold f at he
  rw [single_norm,single_norm] at he
  rcases abs_eq_abs.mp he.symm with hu|hu
  · refine ⟨r,z,b,hz,hb,?_⟩
    funext i
    rw [Unique.eq_default i,hu]
  · refine ⟨r,b,z,hb,hz,?_⟩
    funext i
    rw [Unique.eq_default i,hu,Pi.sub_apply,Pi.sub_apply,neg_sub]

assert_kernel_only scalar_row

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
