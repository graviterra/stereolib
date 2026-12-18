import TetraStereo.Combinatorics.UniversalSpinSeam

/-!
# Existence of a ground energy

Use the decreasing eigenvalue list for a Hermitian operator. Nontriviality
supplies the last index, and the spectral theorem covers every eigenvalue.
-/

namespace TetraStereo.Combinatorics.SpinReturn

theorem bottom_exists {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (H : Module.End ℂ V) (h : H.IsSymmetric) :
    ∃ E : ℂ, Bottom H E := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Module.finrank_pos (R := ℂ) (M := V)).ne'
  refine ⟨↑(h.eigenvalues hn (Fin.last n)), rfl, h.hasEigenvalue_eigenvalues hn _, ?_⟩
  intro e he
  obtain ⟨i, rfl⟩ := h.exists_eigenvalues_eq hn he
  exact h.eigenvalues_antitone hn (Fin.le_last i)

assert_kernel_only bottom_exists

end TetraStereo.Combinatorics.SpinReturn
