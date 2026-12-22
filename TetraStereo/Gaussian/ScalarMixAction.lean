import TetraStereo.Gaussian.ScalarMixKernel
import TetraStereo.Gaussian.ScalarCycleCuts

/-!
# Graviterra — an invertible mixture of identity and shear

A fraction of the copies use the identity and the rest use the
original shear. The operator preserves every common Gaussian cut.
All formulas concern the actual arithmetic realization.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) (s : Finset I)

def maskStage : Operators (model I u hu) :=
  frameStage u hu (fun j => if j ∈ s then some j else none)

def hybrid := liftEnd (model I u hu)
  (maskStage u hu s + stageShear I u hu * maskStage u hu sᶜ)

theorem hybrid_apply (v : V I u hu) :
    hybrid u hu s v = mask u hu s v + shear I u hu (mask u hu sᶜ v) := by
  obtain ⟨f,rfl⟩ := onto _ v
  unfold hybrid shear mask frame
  rw [liftEnd_apply,liftEnd_apply,liftEnd_apply,liftEnd_apply,← map_add]
  rfl

theorem hybrid_graph :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (hybrid u hu s)) := by
  exact has_graph _ _

omit [DecidableEq I] in
theorem uniform_shear : Uniform (shear I u hu) :=
  fun e v => (frame_commute u hu e (fun n => Shear.U (depth n) (slots n)) v).symm

theorem reverse_zero (x : V I u hu) : mask u hu sᶜ (mask u hu s x) = 0 := by
  simpa only [compl_compl] using complement_zero u hu sᶜ x

theorem first_mask (v : V I u hu) : mask u hu s (hybrid u hu s v) = mask u hu s v := by
  rw [hybrid_apply,map_add,mask_twice,← show shear I u hu (mask u hu s (mask u hu sᶜ v)) =
    mask u hu s (shear I u hu (mask u hu sᶜ v)) from uniform_shear u hu _ _,
    complement_zero,AddMonoidHom.map_zero,add_zero]

theorem second_mask (v : V I u hu) :
    mask u hu sᶜ (hybrid u hu s v) = shear I u hu (mask u hu sᶜ v) := by
  rw [hybrid_apply,map_add,reverse_zero,zero_add,← show shear I u hu (mask u hu sᶜ (mask u hu sᶜ v)) =
    mask u hu sᶜ (shear I u hu (mask u hu sᶜ v)) from uniform_shear u hu _ _,mask_twice]

theorem first_split : SplitsAt s (hybrid u hu s) (AddMonoidHom.id _) := by
  refine ⟨fun x => (first_mask u hu s x).symm,?_,fun _ _ => rfl⟩
  intro x
  rw [hybrid_apply,mask_twice,reverse_zero,AddMonoidHom.map_zero,add_zero]
  rfl

theorem second_split : SplitsAt sᶜ (hybrid u hu s) (shear I u hu) := by
  refine ⟨fun x => (second_mask u hu s x).symm,?_,uniform_shear u hu⟩
  intro x
  rw [hybrid_apply,complement_zero,zero_add,mask_twice]
  exact uniform_shear u hu _ _

theorem hybrid_bijective : Bijective (hybrid u hu s) := by
  constructor
  · intro x y h
    have e := congrArg (mask u hu s) h
    have f := congrArg (mask u hu sᶜ) h
    rw [first_mask,first_mask] at e
    rw [second_mask,second_mask] at f
    exact (complement_sum u hu s x).symm.trans
      ((congrArg₂ (· + ·) e ((shear_bijective I u hu).1 f)).trans (complement_sum u hu s y))
  intro y
  obtain ⟨z,rfl⟩ := (shear_bijective I u hu).2 y
  refine ⟨mask u hu s (shear I u hu z) + mask u hu sᶜ z,?_⟩
  rw [hybrid_apply,map_add,mask_twice,complement_zero,add_zero,map_add (mask u hu sᶜ),
      reverse_zero,zero_add,mask_twice,show shear I u hu (mask u hu sᶜ z) =
        mask u hu sᶜ (shear I u hu z) from uniform_shear u hu _ _,complement_sum]

variable (n : ℕ) (s : Finset (Copies n)) [Module ℚ (V (Copies n) u hu)]

theorem hybrid_keeps : Preserves (shared n u hu) (hybrid u hu s) := by
  intro J _ P hp v hv
  have h : mask u hu s ∘ v ∈ P := keep n u hu _ hp v hv
  have h' : mask u hu sᶜ ∘ v ∈ P := keep n u hu _ hp v hv
  have e := (reference n u hu).keep hp _ h'
  have ha := (raw n u hu).inside hp
  have b := (ambient _).diff ha h ((ambient _).diff ha ((ambient _).zero ha) e)
  rw [zero_sub,sub_neg_eq_add] at b
  have eq : hybrid u hu s ∘ v = mask u hu s ∘ v +
      shear (Copies n) u hu ∘ mask u hu sᶜ ∘ v := funext fun _ => hybrid_apply _ _ _ _
  rw [eq]
  exact b

#print axioms hybrid_graph
#print axioms first_split
#print axioms second_split
#print axioms hybrid_bijective
#print axioms hybrid_keeps

end Graviterra.Gaussian.Cycle
end
