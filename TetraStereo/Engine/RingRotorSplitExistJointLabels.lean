import TetraStereo.Engine.RingRotorSplitExistJointTests

/-! # Repeated labels use one sequence of independent Gaussian draws -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {ι : Type} [Fintype ι] {t : ι → ℝ}

open TopologicalSpace
local instance posMeasJntLabels : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelJntLabels : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩


def jointTags (j : ι → Fin (k+1)) := Sum.elim id j

abbrev JointOutput (ι : Type) (k : ℕ) := Packet × Display k × (ι → ℝ)

def jointLift (p : Packet) (z : Fin (k+1) ⊕ ι → ℝ) : JointOutput ι k :=
  (p, limiting (z ∘ Sum.inl), z ∘ Sum.inr)

omit [Fintype ι] in
theorem jointLift_meas (p : Packet) : Measurable (jointLift (ι := ι) (k := k) p) :=
  measurable_const.prodMk ((limiting_meas.comp
    (measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inl i))).prodMk
      (measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inr i)))

omit [Fintype ι] in
theorem joint_nonzero (j : ι → Fin (k+1)) :
    ∀ᵐ z ∂(labels (jointTags j) : Measure (Fin (k+1) ⊕ ι → ℝ)),
      ∀ i, z (Sum.inl i) ≠ 0 := by
  let U := fun y : Fin (k+1) → ℝ => y ∘ jointTags j
  have hu : Measurable U := measurable_pi_lambda _ fun i => measurable_pi_apply (jointTags j i)
  change ∀ᵐ z ∂(standard _).map U, ∀ i, z (Sum.inl i) ≠ 0
  refine (ae_map_iff hu.aemeasurable ?_).mpr (panel_nonzero k)
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).compl

theorem joint_integral (j : ι → Fin (k+1)) (p : Packet) (hp : p.1 = k) (φ : JointTest ι k) :
    (∫ y, φ y ∂(labels (jointTags j) : Measure (Fin (k+1) ⊕ ι → ℝ)).map (jointLift p)) =
      jointLimit φ p (fun i => (j i).val) := by
  let U := fun y : Fin (k+1) → ℝ => y ∘ jointTags j
  have hu : Measurable U := measurable_pi_lambda _ fun i => measurable_pi_apply (jointTags j i)
  change (∫ y, φ y ∂((standard _).map U).map (jointLift p)) = _
  rw [jointLimit,if_pos hp,← Arc.sample_law,Measure.map_map hu (Arc.measurable_sample _),
    Measure.map_map (jointLift_meas p) (hu.comp (Arc.measurable_sample _)),
    integral_map ((jointLift_meas p).comp (hu.comp (Arc.measurable_sample _))).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  rfl

assert_kernel_only joint_nonzero
assert_kernel_only joint_integral
end TetraStereo.Engine.RingSaddle.Vary.Anchor
