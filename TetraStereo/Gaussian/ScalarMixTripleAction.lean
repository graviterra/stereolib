import TetraStereo.Gaussian.ScalarMixAction
import TetraStereo.Gaussian.ScalarMixThree

/-!
# Graviterra — the identity, multiplication by two and a shear

The concrete operator uses three disjoint sets of Gaussian copies.
We retain the actual component masks and the original action.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

def twice (V : Type) [AddCommGroup V] : V →+ V := AddMonoidHom.id V + AddMonoidHom.id V

theorem twice_apply {V : Type} [AddCommGroup V] (x : V) : twice V x = x+x := rfl

theorem twice_old {V : Type} [AddCommGroup V] [Module ℚ V] {D : Old V}
    (l : WithLinear D ℚ) : D.has (ScalarTerms.graph (twice V)) :=
  D.pull (fun b : Option Bool => b.elim true (fun _ => false)) l.sum

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) (s t : Finset I)

def tripleAction := liftEnd (model I u hu)
  (maskStage u hu (s ∪ t) + stageShear I u hu * maskStage u hu (s ∪ t)ᶜ + maskStage u hu t)

theorem triple_apply (v : V I u hu) :
    tripleAction u hu s t v = hybrid u hu (s ∪ t) v + mask u hu t v := by
  obtain ⟨f,rfl⟩ := onto _ v
  unfold tripleAction hybrid mask frame
  rw [liftEnd_apply,liftEnd_apply,liftEnd_apply,← map_add]
  rfl

theorem triple_graph :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (tripleAction u hu s t)) :=
  has_graph _ _

theorem triple_commutes (r : Finset I) (v : V I u hu) :
    tripleAction u hu s t (mask u hu r v) = mask u hu r (tripleAction u hu s t v) := by
  rw [triple_apply,triple_apply,hybrid_apply,hybrid_apply,map_add,map_add,
    mask_comm (s ∪ t) r,mask_comm t r,mask_comm (s ∪ t)ᶜ r]
  exact congrArg (fun z => mask u hu r (mask u hu (s ∪ t) v) + z + mask u hu r (mask u hu t v))
    (uniform_shear u hu _ _)

theorem hybrid_on {a r : Finset I} (h : a ⊆ r) (v : V I u hu) :
    hybrid u hu r (mask u hu a v) = mask u hu a v := by
  have b : mask u hu r (mask u hu a v) = mask u hu a v := by
    rw [mask_cap,Finset.inter_eq_right.mpr h]
  have c : mask u hu rᶜ (mask u hu a v) = 0 := by
    have d := complement_sum u hu r (mask u hu a v)
    rw [b] at d
    exact add_left_cancel (d.trans (add_zero _).symm)
  rw [hybrid_apply,b,c,AddMonoidHom.map_zero,add_zero]

theorem triple_first (dis : Disjoint s t) :
    SplitsAt s (tripleAction u hu s t) (AddMonoidHom.id _) := by
  have e (v) : tripleAction u hu s t (mask u hu s v) = mask u hu s v := by
    rw [triple_apply,hybrid_on u hu Finset.subset_union_left,mask_zero dis.symm,add_zero]
  exact ⟨fun v => (e v).symm.trans (triple_commutes _ _ _ _ _ _), e, fun _ _ => rfl⟩

theorem triple_second : SplitsAt t (tripleAction u hu s t) (twice _) := by
  have e (v) : tripleAction u hu s t (mask u hu t v) = twice _ (mask u hu t v) := by
    rw [triple_apply,hybrid_on u hu Finset.subset_union_right,mask_twice,twice_apply]
  refine ⟨fun v => (e v).symm.trans (triple_commutes _ _ _ _ _ _),?_,?_⟩
  · intro v; rw [e,twice_apply,twice_apply,map_add]
  intro a v
  rw [twice_apply,twice_apply,map_add]

theorem triple_rest : SplitsAt (s ∪ t)ᶜ (tripleAction u hu s t) (shear I u hu) := by
  have dis : Disjoint t (s ∪ t)ᶜ := Finset.disjoint_left.mpr fun _ h g =>
    (Finset.mem_compl.mp g) (Finset.mem_union_right _ h)
  have e (v) : tripleAction u hu s t (mask u hu (s ∪ t)ᶜ v) =
      mask u hu (s ∪ t)ᶜ (shear I u hu v) := by
    rw [triple_apply,mask_zero dis,add_zero,(second_split u hu (s ∪ t)).rev]
  refine ⟨?_,e,uniform_shear u hu⟩
  intro v
  rw [← triple_commutes,e]
  exact uniform_shear u hu _ _

theorem triple_keeps {D : Old (V I u hu)}
    (hd : InAmbient (ambient (model I u hu)) D)
    (h : Preserves D (hybrid u hu (s ∪ t))) (a : Preserves D (mask u hu t)) :
    Preserves D (tripleAction u hu s t) := by
  intro J _ P hp v hv
  have q := hd hp
  have b := (ambient _).diff q (h hp _ hv) ((ambient _).diff q ((ambient _).zero q) (a hp _ hv))
  rw [zero_sub,sub_neg_eq_add] at b
  have e : tripleAction u hu s t ∘ v = hybrid u hu (s ∪ t) ∘ v + mask u hu t ∘ v :=
    funext fun _ => triple_apply _ _ _ _ _
  rwa [e]

#print axioms twice_old
#print axioms triple_graph
#print axioms triple_commutes
#print axioms triple_first
#print axioms triple_second
#print axioms triple_rest
#print axioms triple_keeps

end Graviterra.Gaussian.Cycle
end
