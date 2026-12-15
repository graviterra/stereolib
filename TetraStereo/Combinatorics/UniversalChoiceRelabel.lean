import TetraStereo.Combinatorics.UniversalChoiceRelabelCard
import TetraStereo.Combinatorics.UniversalChoiceSpectrum

/-!
# Flexibility survives every atom relabelling and rigid motion

We can discard the labels, all multiplicities and signed volumes at
once. Even this coarse invariant still takes continuum many values in
the flexible case. Equality of distance supports is not asserted to
imply congruence.
-/
namespace TetraStereo.Combinatorics.Universal.Choice

open Set Cardinal
open Cell UniversalStereo HexagonCage

variable {I A : Type}

noncomputable def squareAt (x : XYZ I → ℝ) (k : I × I) :=
  ‖decode x k.1 - decode x k.2‖^2

def distanceSupport (x : XYZ I → ℝ) := range (squareAt x)

def relabelled (x y : XYZ I → ℝ) :=
  ∃ σ : Equiv.Perm I, Congruent (decode x) (decode y ∘ σ)

theorem relabelled.support {x y : XYZ I → ℝ} (h : relabelled x y) :
    distanceSupport x = distanceSupport y := by
  obtain ⟨σ,R,b,e⟩ := h
  have same (i j : I) : squareAt x (i,j) = squareAt y (σ i,σ j) := by
    simp only [Function.comp_apply] at e
    simp only [squareAt,← e,add_sub_add_right_eq_sub,← map_sub,R.norm_map]
  ext t
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨(σ i,σ j),(same i j).symm⟩
  rintro ⟨⟨i,j⟩,rfl⟩
  exact ⟨(σ.symm i,σ.symm j),by simpa using same (σ.symm i) (σ.symm j)⟩

theorem proper_relabelled {x y : XYZ I → ℝ} (h : Proper (decode x) (decode y)) :
    relabelled x y := by
  obtain ⟨R,b,_,e⟩ := h
  exact ⟨Equiv.refl I,R,b,e⟩

variable [DecidableEq I] [Fintype I] {atoms : List I} {cs : List (Constraint I)}
  (full : ∀ i, i ∈ atoms)
include full

theorem label_moving (f : (XYZ I → ℝ) → A)
    (retain : ∀ x ∈ domain (compile atoms cs), ∀ y ∈ domain (compile atoms cs),
      f x = f y → distanceSupport x = distanceSupport y)
    (moving : countShapes atoms cs = none) :
    #(f '' domain (compile atoms cs)) = 𝔠 := by
  rw [countShapes_eq] at moving
  split at moving
  · contradiction
  rename_i hn
  push Not at hn
  obtain ⟨r,hr,e⟩ := hn
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp e
  have cov := covers_coordinates atoms full
  obtain ⟨tags,x,hx,hf⟩ := (verify_iff cov _ _).mp (census_sound cov hr)
  obtain ⟨_,y,_,_,i,j,ne,all⟩ := flex_some full tags hx hf hs
  apply le_antisymm (coordinate_bound f _)
  apply sweep_lower squareAt f retain ne
  intro t ht
  obtain ⟨p,path,eq⟩ := all t ht
  exact ⟨p,path.target_mem,(i,j),eq⟩

theorem label_fixed (f : (XYZ I → ℝ) → A)
    (invariant : ∀ x ∈ domain (compile atoms cs), ∀ y ∈ domain (compile atoms cs),
      Proper (decode x) (decode y) → f x = f y)
    {n : ℕ} (fixed : countShapes atoms cs = some n) :
    #(f '' domain (compile atoms cs)) ≤ (n : Cardinal) := by
  have c := countShapes_spec full cs
  rw [fixed] at c
  apply le_trans _ c.le
  apply image_bound
  exact fun x hx y hy eq => invariant x hx y hy ((shape_iff atoms full x y).mp eq)

theorem support_continuum_iff (cs : List (Constraint I)) :
    #(distanceSupport '' domain (compile atoms cs)) = 𝔠 ↔ countShapes atoms cs = none := by
  refine ⟨fun h => ?_,label_moving full _ (fun _ _ _ _ e => e)⟩
  cases e : countShapes atoms cs with
  | none => rfl
  | some n =>
    have le := label_fixed full distanceSupport (fun _ _ _ _ m => (proper_relabelled m).support) e
    rw [h] at le
    exact (not_le_of_gt (natCast_lt_aleph0.trans aleph0_lt_continuum) le).elim

assert_kernel_only relabelled.support
assert_kernel_only proper_relabelled
assert_kernel_only label_moving
assert_kernel_only label_fixed
assert_kernel_only support_continuum_iff

end TetraStereo.Combinatorics.Universal.Choice
