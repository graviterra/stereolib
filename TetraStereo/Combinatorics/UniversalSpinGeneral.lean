import TetraStereo.Combinatorics.UniversalSpinCriterion
import TetraStereo.Combinatorics.UniversalSpinUnitary

/-!
# Concealed symmetry change for arbitrary unitary actions

All spaces are finite dimensional. The acting group itself need not be
finite, discrete or finitely generated. The comparison is a dimension
condition on subspaces and their images under intertwining maps.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn
open Module Module.End LinearMap SpinCharacter
variable {G V : Type} [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {C : Module.End ℂ V} {R : G →* Module.End ℂ V} (a b d : Snapshot C R)

omit [FiniteDimensional ℂ V] in
theorem on_ground (hr : Preserves R) :
    Preserves (levelAction a.op a.energy R a.invariant) := by
  intro g x y
  exact hr g x.val y.val

/-- At equal dimension, non-equivalence has a witness consisting of two
subspaces X,Y. Every allowed intertwiner maps X into Y, with dim Y < dim X.
-/
theorem concealed_unitary_iff (hr : Preserves R) (s : ℂ) :
    Concealed a b d s ↔
      Returns C a.op b.op d.op s a.energy b.energy d.energy ∧
      (finrank ℂ (eigenspace a.op a.energy) ≠ finrank ℂ (eigenspace d.op d.energy) ∨
        ∃ X Y, Trapped (levelAction a.op a.energy R a.invariant)
          (levelAction d.op d.energy R d.invariant) X Y ∧ finrank ℂ Y < finrank ℂ X) := by
  classical
  rw [Concealed, SameSymmetry, unitary_iff _ _ (on_ground a hr) (on_ground d hr)]
  constructor
  · rintro ⟨ret,no⟩
    refine ⟨ret, ?_⟩
    by_cases dim : finrank ℂ (eigenspace a.op a.energy) = finrank ℂ (eigenspace d.op d.energy)
    · right
      by_contra empty
      exact no ⟨dim,fun X Y ht => le_of_not_gt fun lt => empty ⟨X,Y,ht,lt⟩⟩
    exact Or.inl dim
  · rintro ⟨ret,ne | ⟨X,Y,ht,lt⟩⟩
    · exact ⟨ret,fun ok => ne ok.1⟩
    · exact ⟨ret,fun ok => lt.not_ge (ok.2 X Y ht)⟩

assert_kernel_only concealed_unitary_iff
assert_kernel_only unitary_minmax

end TetraStereo.Combinatorics.SpinReturn
