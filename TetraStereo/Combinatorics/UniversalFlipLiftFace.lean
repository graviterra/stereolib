import TetraStereo.Combinatorics.UniversalFlipLiftFaceTip

/-!
# Continuous attachment to a moving congruent face

Given labelled triangles with matching side lengths, the unique
orientation-preserving alignment transports a fourth point. The
explicit formula is independent of the spare fourth entry of the
receiving placement. The point being moved may lie in the face.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

open HexagonStrip HexagonCage UniversalStereo UniversalStereo.Shape
open scoped InnerProductSpace unitInterval

noncomputable section

def mount (p q : Pose) : V :=
  q 0 + offsetTip (p 1-p 0) (p 2-p 0) (p 3-p 0) (q 1-q 0) (q 2-q 0)

theorem mount_cont {p q : I → Pose} (cp : Continuous p) (cq : Continuous q)
    (a : ∀ t, 0 < area (p t)) :
    Continuous (fun t => mount (p t) (q t)) := by
  have pc (i) := (continuous_apply i).comp cp
  have qc (i) := (continuous_apply i).comp cq
  exact (qc 0).add (offsetTip_cont ((pc 1).sub (pc 0)) ((pc 2).sub (pc 0))
    ((pc 3).sub (pc 0)) ((qc 1).sub (qc 0)) ((qc 2).sub (qc 0)) a)

theorem mount_self (p : Pose) (a : 0 < area p) : mount p p = p 3 := by
  have e : offsetTip (p 1-p 0) (p 2-p 0) (p 3-p 0) (p 1-p 0) (p 2-p 0) = p 3-p 0 :=
    offsetTip_eq 1 (fun _ _ _ => rfl) _ _ _ a
  rw [mount,e]
  module

private theorem align_two (u v x y : V) (h₁ : ‖u‖^2 = ‖x‖^2) (h₂ : ‖v‖^2 = ‖y‖^2)
    (h₃ : ‖u-v‖^2 = ‖x-y‖^2) :
    ∃ R : Motion, Direct R ∧ R u = x ∧ R v = y := by
  have d : ⟪u,v⟫_ℝ = ⟪x,y⟫_ℝ := by
    rw [norm_sub_sq_real,norm_sub_sq_real,h₁,h₂] at h₃
    linarith only [h₃]
  obtain ⟨R,hR,_,h⟩ := align 0 u x
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₁) (by simp)
  have ds : ⟪x,R v⟫_ℝ = ⟪x,y⟫_ℝ := by rw [← d,← h,R.inner_map_map]
  obtain ⟨S,hS,hx,hy⟩ := align x (R v) y
    ((R.norm_map v).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂)) ds
  exact ⟨R.trans S,hR.trans hS,by rw [LinearIsometryEquiv.trans_apply,h,hx],hy⟩

theorem mount_proper (p q : Pose)
    (h : ∀ i j : Fin 3, lengths p i.castSucc j.castSucc = lengths q i.castSucc j.castSucc)
    (a : 0 < area p) : Proper p (Function.update q 3 (mount p q)) := by
  have e : ‖(p 1-p 0) - (p 2-p 0)‖^2 = ‖(q 1-q 0) - (q 2-q 0)‖^2 := by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact h 1 2
  obtain ⟨R,hR,hx,hy⟩ := align_two (p 1-p 0) (p 2-p 0) (q 1-q 0) (q 2-q 0) (h 1 0) (h 2 0) e
  have tip : mount p q = q 0 + R (p 3-p 0) := by
    rw [mount,← hx,← hy,offsetTip_eq R hR _ _ _ a]
  rw [map_sub] at hx hy tip
  refine ⟨R,q 0 - R (p 0),hR,?_⟩
  intro i
  fin_cases i
  · change R (p 0) + (q 0 - R (p 0)) = q 0
    module
  · change R (p 1) + (q 0 - R (p 0)) = q 1
    linear_combination (norm := module) hx
  · change R (p 2) + (q 0 - R (p 0)) = q 2
    linear_combination (norm := module) hy
  · change R (p 3) + (q 0 - R (p 0)) = mount p q
    rw [tip]
    module

theorem mount_spec (p q : Pose)
    (h : ∀ i j : Fin 3, lengths p i.castSucc j.castSucc = lengths q i.castSucc j.castSucc)
    (a : 0 < area p) :
    let r := Function.update q 3 (mount p q)
    lengths r = lengths p ∧ orient r = orient p := by
  have m := (sameShape_iff 0 _ _).mpr (mount_proper p q h a)
  exact ⟨funext fun i => funext fun j => (m.1 i j).symm,(m.2 1 2 3).symm⟩

assert_kernel_only mount_cont
assert_kernel_only mount_self
assert_kernel_only mount_proper
assert_kernel_only mount_spec

end
end TetraStereo.Combinatorics.Universal.Flip
