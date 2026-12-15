import TetraStereo.Combinatorics.UniversalShapeRotation
import TetraStereo.Combinatorics.HexagonCageMotion

/-!
# A complete invariant of labelled points under proper rigid motions

A first alignment fixes a nonzero vector. If any vector is still
misaligned, its displacement is orthogonal to the first and has nonzero
dot product with its own target. Retain that displacement as a witness.
After the second alignment any remaining error is perpendicular to
both targets and has zero signed volume against them. The mixed Gram
identity with the retained witness forces the error to vanish.

This argument requires no generic-position, distinctness or rank
assumption. All point families, even infinite ones, are allowed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open HexagonStrip HexagonOrbit HexagonCage
open scoped InnerProductSpace

variable {I : Type}

namespace Shape

private theorem nonzero_target {x y : V} (hn : ‖x‖ = ‖y‖) (ne : x ≠ y) : y ≠ 0 := by
  rintro rfl
  exact ne (norm_eq_zero.mp (hn.trans norm_zero))

private theorem witness {x y : V} (hn : ‖x‖ = ‖y‖) (ne : x ≠ y) : ⟪y,x-y⟫_ℝ ≠ 0 := by
  intro hz
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hz
  have hh := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  rw [norm_sub_sq_real,real_inner_comm,hn] at hh
  linarith only [hh,hz]

private theorem det_diff (a b x y : V) :
    det a b (x-y) = det a b x - det a b y := by simp [det]; ring

private theorem last_error {a b d x y : V} (ha : a ≠ 0)
    (ad : ⟪a,d⟫_ℝ = 0) (bd : ⟪b,d⟫_ℝ ≠ 0)
    (ax : ⟪a,x⟫_ℝ = ⟪a,y⟫_ℝ) (bx : ⟪b,x⟫_ℝ = ⟪b,y⟫_ℝ)
    (vol : det a b x = det a b y) : x = y := by
  have e := mixed_gram a b (x-y) a d (x-y)
  have az : ⟪a,x-y⟫_ℝ = 0 := by rw [inner_sub_right,ax,sub_self]
  have bz : ⟪b,x-y⟫_ℝ = 0 := by rw [inner_sub_right,bx,sub_self]
  rw [det_diff,vol,sub_self,zero_mul,ad,az,bz,zero_mul,zero_mul,zero_mul,sub_zero,sub_zero,
    add_zero,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  by_contra ne
  exact (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    (mul_ne_zero bd (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))))) e.symm

theorem rigid (p q : I → V)
    (gram : ∀ i j, ⟪p i,p j⟫_ℝ = ⟪q i,q j⟫_ℝ)
    (vol : ∀ i j k, det (p i) (p j) (p k) = det (q i) (q j) (q k)) :
    ∃ R : Motion, Direct R ∧ ∀ i, R (p i) = q i := by
  have length (i) : ‖p i‖ = ‖q i‖ := by
    have e := gram i i
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  by_cases done : ∀ i, p i = q i
  · exact ⟨LinearIsometryEquiv.refl ℝ V,fun _ _ _ => rfl,done⟩
  obtain ⟨i,ne⟩ := not_forall.mp done
  have hi := nonzero_target (length i) ne
  obtain ⟨R,hR,_,ri⟩ := align 0 (p i) (q i) (length i) (by simp)
  by_cases done' : ∀ j, R (p j) = q j
  · exact ⟨R,hR,done'⟩
  obtain ⟨j,err⟩ := not_forall.mp done'
  have ij : ⟪q i,R (p j)⟫_ℝ = ⟪q i,q j⟫_ℝ := by
    rw [← ri,R.inner_map_map,gram,ri]
  have len := (R.norm_map (p j)).trans (length j)
  have d := witness len err
  obtain ⟨S,hS,si,sj⟩ := align (q i) (R (p j)) (q j) len ij
  let T := R.trans S
  have ti : T (p i) = q i := by rw [show T = R.trans S from rfl,
    LinearIsometryEquiv.trans_apply,ri,si]
  have tj : T (p j) = q j := sj
  have proper : Direct T := hR.trans hS
  refine ⟨T,proper,fun k => last_error hi ?_ d ?_ ?_ ?_⟩
  · rw [inner_sub_right,ij,sub_self]
  · rw [← ti,T.inner_map_map,gram,ti]
  · rw [← tj,T.inner_map_map,gram,tj]
  rw [← ti,← tj,proper,vol,ti,tj]

end Shape

/-- Signed volume here denotes six times the oriented Euclidean volume. -/
noncomputable def volumeAt (a : I) (p : I → V) (i j k : I) : ℝ :=
  det (p i - p a) (p j - p a) (p k - p a)

def SameShape (a : I) (p q : I → V) : Prop :=
  (∀ i j, ‖p i - p j‖^2 = ‖q i - q j‖^2) ∧
  ∀ i j k, volumeAt a p i j k = volumeAt a q i j k

theorem sameShape_iff (a : I) (p q : I → V) : SameShape a p q ↔ Proper p q := by
  constructor
  · rintro ⟨dist,vol⟩
    have gram (i j) : ⟪p i - p a,p j - p a⟫_ℝ = ⟪q i - q a,q j - q a⟫_ℝ := by
      have e : ‖(p i-p a) - (p j-p a)‖^2 = ‖(q i-q a) - (q j-q a)‖^2 := by
        rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,dist]
      rw [norm_sub_sq_real,norm_sub_sq_real (q i-q a) (q j-q a),dist,dist] at e
      linarith only [e]
    obtain ⟨R,hR,match'⟩ := Shape.rigid (fun i => p i-p a) (fun i => q i-q a) gram vol
    refine ⟨R,q a - R (p a),hR,fun i => ?_⟩
    have e := match' i
    rw [map_sub] at e
    linear_combination (norm := module) e
  rintro ⟨R,b,hR,e⟩
  have diff (i j) : q i - q j = R (p i - p j) := by
    rw [← e,← e,add_sub_add_right_eq_sub,map_sub]
  constructor
  · intro i j; rw [diff,R.norm_map]
  intro i j k
  rw [volumeAt,volumeAt,diff,diff,diff,hR]

assert_kernel_only Shape.rigid
assert_kernel_only sameShape_iff

end TetraStereo.Combinatorics.UniversalStereo
