import TetraStereo.Combinatorics.UniversalMolMirrorLine
import TetraStereo.Combinatorics.UniversalMolMirrorDeck

/-!
# A common centroid and two observed sites suffice

The centroid is a reference position. It never contributes a colour
or an extra atom record, even when an actual atom sits at the centroid.
The two additional anchors may repeat in the lower-dimensional cases.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Centered
open HexagonStrip MolIdeal
open scoped InnerProductSpace
noncomputable section
variable {I : Type}

def augment (m : V) (p : I → V) : Option I → V
  | none => m
  | some i => p i

/-- Any prescribed reference position works, whether or not observed. -/
theorem anchors [Nonempty I] (m : V) (p : I → V) :
    ∃ b c : I, Determines (augment m p) none (some b) (some c) := by
  by_cases h : ∃ b : I, p b ≠ m
  · obtain ⟨b,ne⟩ := h
    by_cases t : ∃ c : I, Good m (p b) (p c)
    · obtain ⟨c,k⟩ := t
      exact ⟨b,c,good_determines k⟩
    refine ⟨b,b,line_determines ne ?_⟩
    rintro (_|i)
    · simp [augment,Good]
    exact fun k => t ⟨i,k⟩
  obtain ⟨b⟩ := ‹Nonempty I›
  push Not at h
  refine ⟨b,b,point_determines ?_⟩
  rintro (_|i)
  · rfl
  exact h i

theorem two_anchors [Nonempty I] (m : V) (p : I → V) :
    ∃ b c : I, ∀ M B C : V, Triangle m (p b) (p c) M B C →
      ∃ g, Michel.improper g ∧ ∀ i y, Reads m (p b) (p c) M B C (p i) y ↔ g (p i) = y := by
  obtain ⟨b,c,h⟩ := anchors m p
  refine ⟨b,c,fun M B C t => ?_⟩
  obtain ⟨g,iso,e⟩ := h.place t
  exact ⟨g,iso,fun i y => e (some i) y⟩

variable [Fintype I]

def center (p : I → V) := (Fintype.card I : ℝ)⁻¹ • ∑ i, p i

theorem residual [Nonempty I] (p : I → V) (m : V) :
    (∑ i, (p i - m)) = 0 ↔ m = center p := by
  have nz : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    sub_eq_zero,center]
  constructor
  · intro h
    rw [h,inv_smul_smul₀ nz]
  rintro rfl
  rw [smul_inv_smul₀ nz]

/-- Preservation follows solely from the distance equations. In particular,
neither an assumed matrix representation nor surjectivity is needed. -/
theorem center_map [Nonempty I] {p q : I → V} (σ : Equiv.Perm I)
    {g : V → V} (iso : Isometry g) (e : ∀ i, g (p i) = q (σ i)) :
    g (center p) = center q := by
  have norm (x y : V) : ‖g x - g y‖ = ‖x-y‖ := by
    rw [← dist_eq_norm,← dist_eq_norm,iso.dist_eq]
  have gram (i j : I) : ⟪q (σ i)-g (center p),q (σ j)-g (center p)⟫_ℝ =
      ⟪p i-center p,p j-center p⟫_ℝ := by
    have h : ‖(g (p i)-g (center p)) - (g (p j)-g (center p))‖^2 =
        ‖(p i-center p)-(p j-center p)‖^2 := by
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,norm]
    rw [norm_sub_sq_real,norm_sub_sq_real (p i-center p) (p j-center p),norm,norm] at h
    rw [← e,← e]
    linarith only [h]
  have t : ‖∑ i, (q (σ i)-g (center p))‖^2 = ‖∑ i, (p i-center p)‖^2 := by
    simp only [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,gram]
  rw [Equiv.sum_comp σ (fun i => q i - g (center p)),(residual p _).mpr rfl,
    norm_zero,zero_pow (by decide : 2 ≠ 0)] at t
  exact (residual q _).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp t))

assert_kernel_only anchors
assert_kernel_only two_anchors
assert_kernel_only residual
assert_kernel_only center_map
end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Centered
