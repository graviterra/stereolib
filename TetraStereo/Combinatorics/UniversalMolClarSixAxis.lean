import TetraStereo.Combinatorics.UniversalMolClarSixLocal

/-! # Cycling the three axes of a spin singlet -/
namespace TetraStereo.Clar.Six
open Finset Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

def cycleAxis : Letter → Letter
  | one => one
  | X => Y
  | Y => Z
  | Z => X

def thirdTurn : Obs Bool :=
  fun i j => if j then if i then (1 - Complex.I) / 2 else (-1 + Complex.I) / 2
    else (1 + Complex.I) / 2

theorem turn_det : det thirdTurn = 1 := by
  unfold det thirdTurn
  simp
  ring_nf
  norm_num [Complex.I_sq]

theorem turn_pull (a : Letter) : pull thirdTurn (pauli a) = pauli (cycleAxis a) := by
  funext i j
  cases a <;> cases i <;> cases j <;>
    simp [thirdTurn,cycleAxis,pull,form,pauli,entry,sign,map_ofNat] <;>
    ring_nf <;> norm_num [Complex.I_sq,map_ofNat]

variable {J : Type*} [Fintype J] [DecidableEq J] {r : ℕ} {A : Ens (Spin J) r}

omit [DecidableEq J] in
theorem cycle_weight (w : Quantum.Word J) : weight (cycleAxis ∘ w) = weight w := by
  unfold weight
  congr 1
  ext i
  cases h : w i <;> simp [h,cycleAxis]

theorem cycle_read (ha : Quantum.Invariant A) (w : Quantum.Word J) :
    read A (matrix w) = read A (matrix (cycleAxis ∘ w)) := by
  conv_lhs => rw [←ha _ turn_det,compress,power,matrix,pull_tens]
  simp only [Function.comp_def,turn_pull,matrix]

omit [DecidableEq J] in
theorem omit_of_zero {w : Quantum.Word J} {a : Letter} (h : occurs a w = 0) (i : J) :
    w i ≠ a := by
  intro e
  have m : i ∈ univ.filter (fun j => w j = a) := mem_filter.mpr ⟨mem_univ i,e⟩
  rw [card_eq_zero.mp h] at m
  exact notMem_empty _ m

assert_kernel_only cycle_read
end
end TetraStereo.Clar.Six
