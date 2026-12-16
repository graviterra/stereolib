import TetraStereo.Combinatorics.UniversalMolIdealMichelChirality
import TetraStereo.Combinatorics.UniversalShapeRigid

/-!
# Improper congruence from distances and a single oriented witness

All products of two anchored volumes are determined by the distance
matrix. Thus any single strict reversal propagates to every tetrahedron.
If no anchored volume is nonzero, both configurations have only zero
volumes and a reversing motion is still available. The labels need
neither be finite nor have distinct positions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip HexagonOrbit
open scoped InnerProductSpace

variable {I : Type} {f q : I → V}

private theorem chain_anchor (a : I) (f : I → V) (i j k : I) :
    Three.vol (f a) (f i) (f j) (f k) = volumeAt a f i j k := by
  simp [Three.vol,volumeAt,det]
  ring

private theorem reverse_volumes {g : V → V} (h : Michel.improper g)
    (match' : ∀ i, g (f i) = q i) (a i j k : I) :
    volumeAt a q i j k = -volumeAt a f i j k := by
  rw [← chain_anchor,← chain_anchor,← match',← match',← match',← match',h.2]

private theorem products
    (dist : ∀ i j, ‖f i - f j‖^2 = ‖q i - q j‖^2) (a i j k l m n : I) :
    volumeAt a f i j k * volumeAt a f l m n = volumeAt a q i j k * volumeAt a q l m n := by
  have gram (x y : I) :
      ⟪f x - f a,f y - f a⟫_ℝ = ⟪q x - q a,q y - q a⟫_ℝ := by
    have e : ‖(f x-f a) - (f y-f a)‖^2 = ‖(q x-q a) - (q y-q a)‖^2 := by
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,dist]
    rw [norm_sub_sq_real,norm_sub_sq_real (q x-q a) (q y-q a),dist,dist] at e
    linarith only [e]
  unfold volumeAt
  rw [mixed_gram,mixed_gram]
  simp only [gram]

private theorem opposite (a : I)
    (dist : ∀ i j, ‖f i - f j‖^2 = ‖q i - q j‖^2)
    (orient : (∀ i j k, volumeAt a f i j k = 0) ∨
      ∃ i j k, volumeAt a f i j k * volumeAt a q i j k < 0) :
    ∀ i j k, volumeAt a q i j k = -volumeAt a f i j k := by
  intro i j k
  rcases orient with flat|⟨l,m,n,rev⟩
  · have z := products dist a i j k i j k
    rw [flat,zero_mul] at z
    rw [flat,neg_zero]
    exact mul_self_eq_zero.mp z.symm
  have eq : volumeAt a q l m n = -volumeAt a f l m n := by
    have z := products dist a l m n l m n
    rw [← sq,← sq] at z
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp z.symm with e|e
    · rw [e] at rev
      exact False.elim ((not_lt.mpr (mul_self_nonneg _)) rev)
    exact e
  have ne : volumeAt a f l m n ≠ 0 := by
    intro bad
    rw [bad,zero_mul] at rev
    exact lt_irrefl _ rev
  have pair := products dist a l m n i j k
  rw [eq,neg_mul] at pair
  apply mul_left_cancel₀ ne
  rw [mul_neg,pair,neg_neg]

/-- An improper ambient isometry respecting every label exists precisely
when all squared distances agree and either the configuration is flat
or some anchored tetrahedron strictly reverses orientation. -/
theorem distance_mirror_iff (a : I) (f q : I → V) :
    (∃ g, Michel.improper g ∧ ∀ i, g (f i) = q i) ↔
    (∀ i j, ‖f i - f j‖^2 = ‖q i - q j‖^2) ∧
    ((∀ i j k, volumeAt a f i j k = 0) ∨
      ∃ i j k, volumeAt a f i j k * volumeAt a q i j k < 0) := by
  constructor
  · rintro ⟨g,iso,h⟩
    constructor
    · intro i j
      rw [← h,← h,← dist_eq_norm,← dist_eq_norm,iso.1.dist_eq]
    by_cases flat : ∀ i j k, volumeAt a f i j k = 0
    · exact Or.inl flat
    push Not at flat
    obtain ⟨i,j,k,ne⟩ := flat
    refine Or.inr ⟨i,j,k,?_⟩
    rw [reverse_volumes iso h,mul_neg,← sq]
    exact neg_neg_of_pos (sq_pos_of_ne_zero ne)
  rintro ⟨dist,orient⟩
  have rev := Michel.reflection_improper
  have shape : SameShape a (Michel.reflection ∘ f) q := by
    constructor
    · intro i j
      rw [Function.comp_apply,Function.comp_apply,← dist_eq_norm,rev.1.dist_eq,dist_eq_norm,dist]
    intro i j k
    exact (reverse_volumes rev (f := f) (q := Michel.reflection ∘ f) (fun _ => rfl)
      a i j k).trans (opposite a dist orient i j k).symm
  obtain ⟨R,b,direct,h⟩ := (sameShape_iff ..).mp shape
  refine ⟨fun x => R (Michel.reflection x) + b,⟨?_,?_⟩,h⟩
  · apply Isometry.of_dist_eq
    intro x y
    rw [dist_add_right,R.isometry.dist_eq,rev.1.dist_eq]
  intro x y z w
  rw [Three.vol,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,
    ← map_sub,← map_sub,← map_sub,direct]
  exact rev.2 x y z w

assert_kernel_only distance_mirror_iff

end TetraStereo.Combinatorics.UniversalStereo.MolIdeal
