import TetraStereo.Combinatorics.UniversalMolResonancePhaseHigh

/-! # Laplace expansion for the four-dimensional triplet block -/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.PanelB

theorem det4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2
        - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1
        + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1)
    - M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2
        - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0
        + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0)
    + M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1
        - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0
        + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0)
    - M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1
        - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0
        + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,Fin.default_eq_zero,
    Matrix.det_fin_three,Matrix.submatrix_apply,Fin.val_succ,Fin.val_zero]
  ring!

assert_kernel_only det4

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.PanelB
