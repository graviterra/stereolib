import TetraStereo.Combinatorics.UniversalMolClarTorusIsometry

/-! # The exact one-axis ambiguity among all total-singlet mixtures

Every ensemble compatible with a code table has a unique coefficient
ensemble of the same width. Only the coefficient diagonal is measured.
An extra common X setting allows completely unrestricted competitors.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
variable {h r t : ℕ} {A : Ens (Label h) r} {B : Ens (State h) t}

def recover (B : Ens (State h) t) : Ens (Label h) t :=
  fun s j => extract (ket B j) s

@[simp] theorem recover_prepare (A : Ens (Label h) r) : recover (prepare A) = A := by
  funext s j
  rw [recover,prepare_column,extract_superpose]
  rfl

theorem prepare_injective : Function.Injective (prepare (h := h) (r := r)) :=
  Function.LeftInverse.injective recover_prepare

theorem same_support (e : SameZ (prepare A) B) (j : Fin t) : OnCode (ket B j) := by
  intro x n
  by_contra! z
  have p := e x
  rw [prepare_entry_off A z] at p
  exact n ((Support.row_zero _ _).mp p.symm j)

theorem prepare_recover (s : Support.TotalSinglet B) (e : SameZ (prepare A) B) :
    prepare (recover B) = B := by
  have t := Support.drawn_iff.mp ((prepare_inside A).confine (interiorChart h) s e)
  funext x j
  change ket (prepare (recover B)) j x = ket B j x
  rw [prepare_column]
  exact congrFun (reconstruct (sections (t j) (same_support e j))) x

theorem mixed_fiber :
    Support.TotalSinglet B ∧ SameZ (prepare A) B ↔
      ∃! C : Ens (Label h) t, prepare C = B ∧ SameZ A C := by
  constructor
  · rintro ⟨s,e⟩
    have v := prepare_recover s e
    exact ⟨recover B,⟨v,prepare_table.mp (by rwa [v])⟩,
      fun C u => prepare_injective (u.1.trans v.symm)⟩
  rintro ⟨C,⟨rfl,z⟩,_⟩
  exact ⟨prepare_singlet C,prepare_table.mpr z⟩

theorem two_setting_fiber :
    SameZ (prepare A) B ∧ Support.SameX (prepare A) B ↔
      ∃! C : Ens (Label h) t, prepare C = B ∧ SameZ A C := by
  rw [← mixed_fiber]
  constructor
  · rintro ⟨z,x⟩
    exact ⟨((prepare_inside A).confine_x (interiorChart h) z x).singlet,z⟩
  rintro ⟨s,z⟩
  refine ⟨z,?_⟩
  unfold Support.SameX Support.xSetting
  rw [s _ Support.gate_det Support.gate_ortho,
    prepare_singlet A _ Support.gate_det Support.gate_ortho]
  exact z

theorem matching_fiber :
    Support.Drawn (edge h) B ∧ SameZ (prepare A) B ↔
      ∃! C : Ens (Label h) t, prepare C = B ∧ SameZ A C := by
  constructor
  · exact fun e => mixed_fiber.mp ⟨e.1.singlet,e.2⟩
  rintro ⟨C,⟨rfl,z⟩,_⟩
  exact ⟨prepare_member C,prepare_table.mpr z⟩

assert_kernel_only prepare_recover
assert_kernel_only mixed_fiber
assert_kernel_only two_setting_fiber
assert_kernel_only matching_fiber
end
end TetraStereo.Clar.Torus
