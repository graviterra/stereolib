import TetraStereo.Combinatorics.UniversalSpinNetwork

/-!
# Shifting a candidate ground energy to zero

Subtracting the Hamiltonian from a real scalar sends its lowest energy
to the top of the shifted spectrum. Eigenspaces and commuting actions
are preserved, including on a degenerate level.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Module.End LinearMap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (H : Module.End ℂ V) (E : ℝ)

def shift : Module.End ℂ V := (E : ℂ) • 1 - H

theorem shift_symm (h : H.IsSymmetric) : (shift H E).IsSymmetric := by
  have hid : (1 : Module.End ℂ V).IsSymmetric := fun _ _ => rfl
  exact (hid.smul (c := (E : ℂ)) (by simp)).sub h

theorem shift_commute (U : Module.End ℂ V) (hu : Commute H U) :
    Commute (shift H E) U :=
  ((Commute.one_left U).smul_left (E : ℂ)).sub_left hu

theorem shift_level (z : ℂ) :
    eigenspace (shift H E) z = eigenspace H ((E : ℂ) - z) := by
  ext x
  rw [mem_eigenspace_iff, mem_eigenspace_iff, shift, sub_apply, smul_apply,
    Module.End.one_apply, sub_smul, sub_eq_iff_eq_add, eq_sub_iff_add_eq]
  rw [add_comm, eq_comm]

theorem shift_space : eigenspace (shift H E) 0 = eigenspace H (E : ℂ) := by
  rw [shift_level, sub_zero]

theorem shift_eigen (z : ℂ) :
    (shift H E).HasEigenvalue z ↔ H.HasEigenvalue ((E : ℂ) - z) := by
  rw [hasEigenvalue_iff, shift_level, hasEigenvalue_iff]

theorem shift_iff :
    Bottom H (E : ℂ) ↔ (shift H E).HasEigenvalue 0 ∧
      ∀ z : ℂ, (shift H E).HasEigenvalue z → z.re ≤ 0 := by
  rw [shift_eigen H E 0, sub_zero]
  constructor
  · rintro ⟨_, hE, low⟩
    refine ⟨hE, fun z hz => ?_⟩
    have h := low _ ((shift_eigen H E z).mp hz)
    rw [Complex.sub_re] at h
    exact (le_sub_self_iff _).mp h
  · rintro ⟨hE, high⟩
    refine ⟨rfl, hE, fun z hz => ?_⟩
    have h := high ((E : ℂ) - z) ((shift_eigen H E _).mpr (by rwa [sub_sub_cancel]))
    rw [Complex.sub_re] at h
    exact sub_nonpos.mp h

assert_kernel_only shift_symm
assert_kernel_only shift_commute
assert_kernel_only shift_level
assert_kernel_only shift_space
assert_kernel_only shift_eigen
assert_kernel_only shift_iff

end TetraStereo.Combinatorics.SpinReturn.Positive
