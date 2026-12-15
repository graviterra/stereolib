import TetraStereo.Combinatorics.UniversalAtlasSenseRigid

/-! # Arbitrary-rank rigid registration, allowing reflections -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open HexagonStrip
noncomputable section

abbrev Motion := V ≃ᵢ V
abbrev Linear := V ≃ₗᵢ[ℝ] V

variable {I : Type} {p q : I → V}

theorem affine_of_sq (same : ∀ i j, ‖p i - p j‖^2 = ‖q i - q j‖^2) :
    ∃ (R : Linear) (b : V), ∀ i, R (p i) + b = q i := by
  rcases Atlas.proper_or_neg same with ⟨R,b,_,e⟩|⟨R,b,_,e⟩
  · exact ⟨R,b,e⟩
  refine ⟨R.trans (LinearIsometryEquiv.neg ℝ),-b,fun i => ?_⟩
  change -(R (p i)) + -b = q i
  rw [← neg_add,e,Pi.neg_apply,neg_neg]

theorem motion_iff : (∀ i j, ‖p i - p j‖^2 = ‖q i - q j‖^2) ↔
    ∃ F : Motion, ∀ i, F (p i) = q i := by
  constructor
  · intro same
    obtain ⟨R,b,h⟩ := affine_of_sq same
    exact ⟨R.toIsometryEquiv.trans (IsometryEquiv.vaddConst b),h⟩
  rintro ⟨F,e⟩ i j
  rw [← e,← e,← dist_eq_norm,← dist_eq_norm,F.dist_eq]

assert_kernel_only motion_iff
assert_kernel_only affine_of_sq
end
end TetraStereo.Combinatorics.UniversalStereo.Path
