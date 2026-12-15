import TetraStereo.Combinatorics.UniversalShapeRigid

/-!
# One common orientation choice for a squared distance table

The mixed Gram identity recovers the product of two oriented volumes,
including when their origins differ. A single nonzero volume then fixes
the sign of every volume. If all volumes vanish, either orientation works.
The argument allows repeated points and arbitrary index types.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip HexagonCage
open scoped InnerProductSpace

variable {I : Type} {p q : I → V}

theorem inner_of_distances (eq : ∀ i j, ‖p i - p j‖^2 = ‖q i - q j‖^2) (i j k l : I) :
    ⟪p i - p j,p k - p l⟫_ℝ = ⟪q i - q j,q k - q l⟫_ℝ := by
  have a := eq i k
  have b := eq i l
  have c := eq j k
  have d := eq j l
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right] at a b c d ⊢
  linarith only [a,b,c,d]

theorem volume_product (eq : ∀ i j, ‖p i - p j‖^2 = ‖q i - q j‖^2)
    (a i j k b x y z : I) :
    volumeAt a p i j k * volumeAt b p x y z = volumeAt a q i j k * volumeAt b q x y z := by
  simp only [volumeAt,HexagonOrbit.mixed_gram,inner_of_distances eq]

theorem volume_neg (a : I) (p : I → V) (i j k : I) :
    volumeAt a (-p) i j k = -volumeAt a p i j k := by
  simp [volumeAt,det]
  ring

theorem neg_distance (p : I → V) (i j : I) :
    ‖(-p) i - (-p) j‖^2 = ‖p i - p j‖^2 := by
  rw [Pi.neg_apply,Pi.neg_apply,← neg_sub',norm_neg]

/-- Up to translation and proper rotation, there are at most two poses
with one fixed squared distance table. -/
theorem proper_or_neg (eq : ∀ i j, ‖p i - p j‖^2 = ‖q i - q j‖^2) :
    Proper p q ∨ Proper p (-q) := by
  by_cases direct : ∀ a i j k, volumeAt a p i j k = volumeAt a q i j k
  · left
    rcases isEmpty_or_nonempty I with empty | someI
    · exact ⟨LinearIsometryEquiv.refl ℝ V,0,fun _ _ _ => rfl,fun i => isEmptyElim i⟩
    obtain ⟨a⟩ := someI
    exact (sameShape_iff a p q).mp ⟨eq,direct a⟩
  push Not at direct
  obtain ⟨a,i,j,k,ne⟩ := direct
  have sqs : volumeAt a p i j k ^ 2 = volumeAt a q i j k ^ 2 := by
    rw [sq,sq,volume_product eq]
  have flip := (sq_eq_sq_iff_eq_or_eq_neg.mp sqs).resolve_left ne
  have nz : volumeAt a p i j k ≠ 0 := by
    intro h
    exact ne (by linarith only [h,flip])
  right
  apply (sameShape_iff a p (-q)).mp
  refine ⟨fun x y => (eq x y).trans (neg_distance q x y).symm,?_⟩
  intro x y z
  apply mul_left_cancel₀ nz
  rw [volume_product eq,volume_neg,flip,neg_mul_neg]

assert_kernel_only inner_of_distances
assert_kernel_only volume_product
assert_kernel_only volume_neg
assert_kernel_only neg_distance
assert_kernel_only proper_or_neg
end TetraStereo.Combinatorics.UniversalStereo.Atlas
