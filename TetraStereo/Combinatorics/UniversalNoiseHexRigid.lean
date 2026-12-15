import TetraStereo.Combinatorics.UniversalNoiseHexCycle
import TetraStereo.Combinatorics.UniversalAtlasSenseRigid
import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Rigid reconstruction from the three labelled opposite spans

The one-hop, two-hop and opposite pairs exhaust the distance table of
six labelled points. With the first two classes fixed, the labelled
opposite squared spans therefore identify a single class under all
Euclidean isometries. Reflections are included. When a chosen signed
volume is nonzero, its sign selects the class under proper motions.
No positivity, injectivity or generic-position hypothesis is needed
for the orientation-forgetting result.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip HexagonCage UniversalStereo
noncomputable section

variable {q : ℝ} {p p' : Fin 6 → V}

theorem raw_distances
    (one : ∀ i, ‖p i - p (i+1)‖^2 = ‖p' i - p' (i+1)‖^2)
    (two : ∀ i, ‖p i - p (i+2)‖^2 = ‖p' i - p' (i+2)‖^2)
    (eq : obs p = obs p') (i j : Fin 6) :
    ‖p i - p j‖^2 = ‖p' i - p' j‖^2 := by
  have all : ∀ i j : Fin 6,
      i=j ∨ j=i+1 ∨ i=j+1 ∨ j=i+2 ∨ i=j+2 ∨ j=i+3 := by decide
  rcases all i j with rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · exact one i
  · rw [norm_sub_rev,norm_sub_rev (p' (j+1))]
    exact one j
  · exact two i
  · rw [norm_sub_rev,norm_sub_rev (p' (j+2))]
    exact two j
  fin_cases i
  · exact congrFun eq 0
  · exact congrFun eq 1
  · exact congrFun eq 2
  · rw [norm_sub_rev,norm_sub_rev (p' _)]
    exact congrFun eq 0
  · rw [norm_sub_rev,norm_sub_rev (p' _)]
    exact congrFun eq 1
  · rw [norm_sub_rev,norm_sub_rev (p' _)]
    exact congrFun eq 2

private theorem rigid_of_distances {I : Type} {x y : I → V}
    (eq : ∀ i j, ‖x i - x j‖^2 = ‖y i - y j‖^2) :
    HexagonCage.Congruent x y := by
  rcases Atlas.proper_or_neg eq with ⟨R,b,_,e⟩ | ⟨R,b,_,e⟩
  · exact ⟨R,b,e⟩
  refine ⟨R.trans (LinearIsometryEquiv.neg ℝ),-b,fun i => ?_⟩
  change -(R (x i)) + -b = y i
  rw [← neg_add,e,Pi.neg_apply,neg_neg]

theorem raw_congruent
    (one : ∀ i, ‖p i - p (i+1)‖^2 = ‖p' i - p' (i+1)‖^2)
    (two : ∀ i, ‖p i - p (i+2)‖^2 = ‖p' i - p' (i+2)‖^2)
    (eq : obs p = obs p') : HexagonCage.Congruent p p' :=
  rigid_of_distances (raw_distances one two eq)

theorem obs_of_congruent (e : HexagonCage.Congruent p p') : obs p = obs p' := by
  obtain ⟨R,b,r⟩ := e
  simp only [obs,← r,add_sub_add_right_eq_sub,← map_sub,R.norm_map]

theorem affine_of_congruent (e : HexagonCage.Congruent p p') :
    ∃ f : V ≃ᵃⁱ[ℝ] V, ∀ i, f (p i) = p' i := by
  obtain ⟨R,b,r⟩ := e
  exact ⟨R.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ b),r⟩

variable (h : Cycle q p) (g : Cycle q p')
include h g

theorem Cycle.same_distances (eq : obs p = obs p') (i j : Fin 6) :
    ‖p i - p j‖^2 = ‖p' i - p' j‖^2 :=
  raw_distances (fun t => (h t).1.trans (g t).1.symm)
    (fun t => (h t).2.trans (g t).2.symm) eq i j

theorem Cycle.congruent (eq : obs p = obs p') : HexagonCage.Congruent p p' :=
  rigid_of_distances (h.same_distances g eq)

theorem Cycle.congruent_iff : HexagonCage.Congruent p p' ↔ obs p = obs p' :=
  ⟨obs_of_congruent,h.congruent g⟩

theorem Cycle.affine (eq : obs p = obs p') :
    ∃ f : V ≃ᵃⁱ[ℝ] V, ∀ i, f (p i) = p' i :=
  affine_of_congruent (h.congruent g eq)

theorem Cycle.rescaled_congruent (eq : obs p = obs p') (s t : ℝ) (st : s^2 = t^2) :
    HexagonCage.Congruent (fun i => s • p i) (fun i => t • p' i) := by
  apply rigid_of_distances
  intro i j
  rw [← smul_sub,← smul_sub,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,st,h.same_distances g eq]

theorem Cycle.scaled_congruent (eq : obs p = obs p') (s : ℝ) :
    HexagonCage.Congruent (fun i => s • p i) (fun i => s • p' i) :=
  h.rescaled_congruent g eq s s rfl

theorem Cycle.proper_or_neg (eq : obs p = obs p') :
    Proper p p' ∨ Proper p (-p') :=
  Atlas.proper_or_neg (h.same_distances g eq)

/-- One orientation bit suffices once a noncoplanar labelled tetrahedron
has been selected. No location is assumed to work for every cycle. -/
theorem Cycle.proper_iff_sign (eq : obs p = obs p') {a i j k : Fin 6}
    (nz : volumeAt a p i j k ≠ 0) :
    Proper p p' ↔ decide (0 < volumeAt a p i j k) = decide (0 < volumeAt a p' i j k) := by
  rw [← sameShape_iff a]
  have dist := h.same_distances g eq
  constructor
  · intro same
    rw [same.2 i j k]
  intro sign
  have vol := HexagonOrbit.same_of_sign
    (show volumeAt a p i j k ^ 2 = volumeAt a p' i j k ^ 2 by
      rw [sq,sq,Atlas.volume_product dist]) sign
  refine ⟨dist,fun x y z => mul_left_cancel₀ nz ?_⟩
  rw [Atlas.volume_product dist,vol]

assert_kernel_only raw_distances
assert_kernel_only raw_congruent
assert_kernel_only obs_of_congruent
assert_kernel_only affine_of_congruent
assert_kernel_only Cycle.same_distances
assert_kernel_only Cycle.congruent
assert_kernel_only Cycle.congruent_iff
assert_kernel_only Cycle.affine
assert_kernel_only Cycle.rescaled_congruent
assert_kernel_only Cycle.scaled_congruent
assert_kernel_only Cycle.proper_or_neg
assert_kernel_only Cycle.proper_iff_sign
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
