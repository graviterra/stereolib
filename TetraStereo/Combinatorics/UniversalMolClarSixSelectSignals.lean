import TetraStereo.Combinatorics.UniversalMolClarSixSelectWing

/-! # A single finite-ratio product setting separating the entire disk
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

def pivot : Sites Idx := .inr 13

theorem axis_sym {w : Letter} (h : w ≠ Letter.Y) : Quantum.Sym (pauli w) := by
  cases w <;> simp_all [Quantum.Sym,pauli,entry]

theorem read_zero {H : Type*} [Fintype H] (D M : Obs H) (h : pair D M = 0) : Six.probe M D = 0 := by
  change (pair D M).re = 0
  rw [h,Complex.zero_re]

theorem real_visible : ¬ ∀ t, pair (block 0 0 1) (held pivot eye t) = 0 := by
  have u : Uniform (query probe) :=
    fun _ _ a b c z w => ray_singlet a b c z ((query_iff _).mp w)
  intro h
  have m : pauli (probe pivot) = eye := by
    rw [show probe pivot = Letter.one by decide +kernel]
    funext x y; cases x <;> cases y <;> simp [pauli,entry,eye]
  have g (i) (_ : i ≠ pivot) : Quantum.Sym (pauli (probe i)) := axis_sym (extra_real 7 i)
  have e : pair (block 0 0 1) (matrix probe) = 0 :=
    held_vanish (L := pauli ∘ probe) h m g
  exact (uniform_iff.mp u).1 (read_zero _ _ e)

theorem imag_visible : ¬ ∀ t, pair (block 0 0 Complex.I) (held pivot (pauli Letter.Y) t) = 0 := by
  intro h
  have g (i) (v : i ≠ pivot) : Quantum.Sym (pauli (Circle.test false i)) := by
    have ok : ∀ k, k ≠ pivot → Circle.test false k ≠ Letter.Y := by decide +kernel
    exact axis_sym (ok i v)
  have e : pair (block 0 0 Complex.I) (matrix (Circle.test false)) = 0 :=
    held_vanish (L := pauli ∘ Circle.test false) h rfl g
  have z : imagSlope (test false) = 0 := read_zero _ _ e
  norm_num [(test_slopes false).2.2.2] at z

abbrev Knobs := Sites Idx × Bool → ℕ

theorem visible :
    ∃ t : Knobs, pair (block 0 0 1) (held pivot eye t) ≠ 0 ∧
      pair (block 0 0 Complex.I) (held pivot (pauli Letter.Y) t) ≠ 0 :=
  both real_visible imag_visible

assert_kernel_only visible
end
end TetraStereo.Clar.Patch50.Rigidity
