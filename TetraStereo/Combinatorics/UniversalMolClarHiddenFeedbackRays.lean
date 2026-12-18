import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackPhase
import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteLaboratory

/-! # Weighted Pauli rays, outcome splitting, and the ordinary laboratory alphabet -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

/-- A nonnegative multiple of a Pauli outcome, including the zero effect. -/
def PauliRay (r : Bool) (a : Bra) :=
  ∃ c : Tri, (r = true → c ≠ 2) ∧ ∃ u : Bra, OnAxis u c ∧
    ∃ t : ℝ, 0 ≤ t ∧ ket a = t • ket u

/-- The stored rows are tested after the local singlet-to-equality change
of coordinates. It permutes axis signs and preserves each Pauli axis. -/
def PauliRows {I Z : Type*} [Fintype Z] (r : Bool) (F : Sites I → Z → Bra) :=
  (∀ i, Frame (F i)) ∧ ∀ i z, PauliRay r (gauge F i z)

theorem pauli_palette {I : Type*} {F : Sites I → Bool → Bra} {C : Sites I → Tri}
    (r : Bool) (p : Palette F C) (e : r = true → ∀ i, C i ≠ 2) : PauliRows r F :=
  ⟨p.frame,fun i z => ⟨C i,fun a => e a i,gauge F i z,(gauge_palette p).pin i z,
    1,zero_le_one,(one_smul _ _).symm⟩⟩

theorem pauli_frames {I : Type*} {F : Sites I → Bool → Bra}
    (p : PauliFrames F) : PauliRows false F :=
  pauli_palette false p.choose_spec (by simp)

theorem pauli_physical {I : Type*} (a : Bits I) :
    PauliRows true (fun i => Physical.bra (a i)) := by
  apply pauli_palette true (C := fun i => colorOf (a i))
    ⟨fun i => (rows_unit (Physical.basis a) i).1,fun i => physical_axis (a i)⟩
  intro _ i
  unfold colorOf
  split <;> decide

theorem pauli_xyz {I : Type*} (C : Sites I → Tri) :
    PauliRows false (fun i => XYZ.gate (C i)) := by
  have u : Product.Basis (row fun i => XYZ.gate (C i)) :=
    ⟨fun _ _ => rfl,fun i => XYZ.orthogonal (C i)⟩
  exact pauli_palette false (C := C)
    ⟨fun i => (rows_unit u i).1,fun i => xyz_axis (C i)⟩ (by simp)

assert_kernel_only pauli_frames
assert_kernel_only pauli_physical
assert_kernel_only pauli_xyz

end
end TetraStereo.Clar.Hidden
