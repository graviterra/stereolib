import TetraStereo.Combinatorics.UniversalFlipLiftRotate
import TetraStereo.Combinatorics.UniversalFlipLiftGram

/-!
# Matching both endpoints without changing a distance curve

The relative proper rotation moves continuously from the identity.
The two constant translations are blended with the same path parameter.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Shape

open HexagonStrip HexagonCage
open scoped unitInterval InnerProductSpace

set_option maxHeartbeats 600000 in
private theorem triple (u v : Fin 3 → V)
    (h : det (u 0) (u 1) (u 2) = det (v 0) (v 1) (v 2)) :
    ∀ i j k, det (u i) (u j) (u k) = det (v i) (v j) (v k) := by
  intro i j k
  change det (u ⟨0,by decide⟩) (u ⟨1,by decide⟩) (u ⟨2,by decide⟩) =
    det (v ⟨0,by decide⟩) (v ⟨1,by decide⟩) (v ⟨2,by decide⟩) at h
  unfold det at *
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | ring1 | linear_combination h | linear_combination -h

theorem four_proper (p q : Fin 4 → V)
    (d : ∀ i j, ‖p i - p j‖^2 = ‖q i - q j‖^2)
    (vol : volumeAt 0 p 1 2 3 = volumeAt 0 q 1 2 3) : Proper p q := by
  let u := fun i : Fin 3 => p i.succ - p 0
  let v := fun i : Fin 3 => q i.succ - q 0
  have gr : Matrix.gram ℝ u = Matrix.gram ℝ v := by
    rw [← gramOf_eq,← gramOf_eq,show (fun i j => ‖p i-p j‖^2) =
      (fun i j => ‖q i-q j‖^2) from funext fun i => funext (d i)]
  obtain ⟨R,hr,e⟩ := rigid u v (fun i j => congrArg (fun A => A i j) gr) (triple u v vol)
  refine ⟨R,q 0 - R (p 0),hr,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => module
  | succ i =>
    have hi := e i
    unfold u v at hi
    rw [map_sub] at hi
    linear_combination (norm := module) hi

theorem matchEnds (p q : Fin 4 → V) (z : I → Fin 4 → V)
    (cont : ∀ i, Continuous fun t => z t i)
    (left : Proper (z 0) p) (right : Proper (z 1) q) :
    ∃ γ : Path p q, ∀ t i j, ‖γ t i - γ t j‖^2 = ‖z t i - z t j‖^2 := by
  obtain ⟨A,a,ha,hl⟩ := left
  obtain ⟨B,b,hb,hr⟩ := right
  have inv : Direct A.symm := by
    intro u v w
    have eq := ha (A.symm u) (A.symm v) (A.symm w)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using eq.symm
  obtain ⟨R,r0,r1,hc⟩ := rotationPath (A.symm.trans B) (inv.trans hb)
  let f (t : I) (i : Fin 4) := R t (A (z t i)) + ((1-(t:ℝ)) • a + (t:ℝ) • b)
  have cf : Continuous f := by
    refine continuous_pi fun i => ?_
    exact (hc _ (A.continuous.comp (cont i))).add (by fun_prop)
  have l : f 0 = p := by funext i; simpa [f,r0] using hl i
  have r : f 1 = q := by funext i; simpa [f,r1] using hr i
  let γ : Path p q := ⟨⟨f,cf⟩,l,r⟩
  refine ⟨γ,fun t i j => ?_⟩
  change ‖f t i - f t j‖^2 = _
  unfold f
  rw [add_sub_add_right_eq_sub,← map_sub,← map_sub,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]

assert_kernel_only four_proper
assert_kernel_only matchEnds

end TetraStereo.Combinatorics.UniversalStereo.Shape
