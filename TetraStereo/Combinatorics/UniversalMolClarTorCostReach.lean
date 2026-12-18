import TetraStereo.Combinatorics.UniversalMolClarTorCostDirections

/-! # Sharp costs for realizing each logical letter

The two charges are total Pauli weight and the number of physical
sites carrying X or Y. The optional real restriction excludes Y
from the measurable physical words and from the logical alphabet.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

def spins : Letter → ℕ
  | one => 0
  | Z => 2
  | Y => 3
  | X => 4

def flips : Letter → ℕ
  | one | Z => 0
  | X | Y => 2

def usable (r : Bool) (a : Letter) := r = true → a ≠ Y

def permitted {J : Type*} (r : Bool) (w : Quantum.Word J) := r = true → ∀ j, w j ≠ Y

def Local (r : Bool) (s f : ℕ) (O : Obs Bool) :=
  ∃ w : Probe, permitted r w ∧ Quantum.weight w ≤ s ∧ other Z w ≤ f ∧ O = cell w

def Logical (r : Bool) (s f : ℕ) (O : Obs Bool) :=
  ∃ a, usable r a ∧ spins a ≤ s ∧ flips a ≤ f ∧ O = pauli a

variable {r : Bool} {s f : ℕ}

theorem local_eye : Span (Local r s f) eye := by
  refine .atom ⟨fun _ => one,fun _ _ => by simp,?_,?_,identity.symm⟩ <;>
    simp [Quantum.weight,other]

theorem local_z (le : 2 ≤ s) : Span (Local r s f) (pauli Z) := by
  obtain ⟨i,n⟩ := contact_exists
  have p : permitted r (contact i) := by
    intro _ j
    rcases contact_z i j with e|e <;> simp [e]
  refine span_z local_eye (.atom ⟨contact i,p,(weight_both ..).trans le,?_,rfl⟩)
    (diagonal (contact_z i)) n
  rw [contact_flips]
  exact Nat.zero_le _

theorem test_flips (b : Bool) : other Z (Circle.test b) = 2 := by
  have e : (univ.filter fun j => Circle.test b j ≠ one ∧ Circle.test b j ≠ Z) =
      ({.inr 9,.inr 13} : Finset Circle.Position) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    cases b <;> revert j <;> decide +kernel
  rw [other,e]
  decide +kernel

theorem test_x : cell (Circle.test true) false true + cell (Circle.test true) true false ≠ 0 := by
  intro z
  have a := real_response (Circle.test true)
  rw [z,mul_zero,Circle.xxzz,Circle.xxzz] at a
  norm_num at a

theorem test_y : cell (Circle.test false) false true - cell (Circle.test false) true false ≠ 0 := by
  intro z
  have a := imaginary_response (Circle.test false)
  rw [z,mul_zero,Circle.xyz,Circle.xyz] at a
  norm_num at a

theorem local_x (le : 4 ≤ s) (fe : 2 ≤ f) : Span (Local r s f) (pauli X) := by
  have p : permitted r (Circle.test true) := fun _ => Circle.real_word
  exact span_x local_eye (local_z (by omega))
    (.atom ⟨Circle.test true,p,Circle.test_weight.2.trans_le le,(test_flips true).trans_le fe,rfl⟩)
    (real_cells _ Circle.real_word _ _) test_x

theorem local_y (le : 3 ≤ s) (fe : 2 ≤ f) : Span (Local false s f) (pauli Y) := by
  have p : permitted false (Circle.test false) := by simp [permitted]
  exact span_y local_eye (local_z (by omega))
    (.atom ⟨Circle.test false,p,Circle.test_weight.1.trans_le le,(test_flips false).trans_le fe,rfl⟩)
    (three_spins Circle.test_weight.1.le) test_y

theorem reach (a : Letter) (g : usable r a) : Span (Local r (spins a) (flips a)) (pauli a) := by
  cases a with
  | one => rw [pauli_one];exact local_eye
  | Z => exact local_z le_rfl
  | X => exact local_x le_rfl le_rfl
  | Y =>
    cases r
    · exact local_y le_rfl le_rfl
    exact (g rfl rfl).elim

assert_kernel_only test_flips
assert_kernel_only local_x
assert_kernel_only local_y
assert_kernel_only reach
end
end TetraStereo.Clar.TorCost
