import TetraStereo.Combinatorics.UniversalMolClarSixBonds

/-! # One- and two-spin tests between different singlet products

The half-turn selection rule holds for off-diagonal transitions
as well as densities. Every transition with exactly one active
site vanishes, and through weight two it is symmetric.
-/
namespace TetraStereo.Clar.Six
open Finset Equiv Inertia Letter Quantum
open scoped Classical ComplexConjugate
noncomputable section

theorem lift_form {H : Type*} [Fintype H] (U O : Obs H) (f g : H → ℂ) :
    form (lift U f) (lift U g) O = form f g (pull U O) := by
  simp only [form,lift,pull,map_sum,map_mul,sum_mul,mul_sum]
  rw [duality,sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] {w : Quantum.Word (Sites I)}
  {a : Letter}

def transition (p q : Perm I) (w : Quantum.Word (Sites I)) :=
  form (Bonds.bond p) (Bonds.bond q) (matrix w)

theorem transition_cancel (p q : Perm I) (ha : a ≠ one) (h : other a w = 1) :
    transition p q w = 0 := by
  have e := lift_form (power (Sites I) (half a)) (matrix w) (Bonds.bond p) (Bonds.bond q)
  rw [Bonds.rotation p (half_det _ ha),Bonds.rotation q (half_det _ ha)] at e
  conv_rhs at e =>
    rw [power,matrix,pull_tens]
    simp only [Function.comp_apply,half_pull a _ ha]
    rw [tens_scaled (fun i => pauli (w i)) (fun j => factor a (w j)),factor_product,h,pow_one]
  have f : transition p q w = -transition p q w := by
    unfold transition
    conv_lhs => rw [e]
    change form _ _ (scaled (-1) (matrix w)) = _
    simp [form,scaled]
  linear_combination f / 2

theorem transition_one (p q : Perm I) (h : weight w = 1) : transition p q w = 0 := by
  have x := split_weight (a := X) (by decide) w
  have y := split_weight (a := Y) (by decide) w
  have all := partition_weight w
  have k : other X w = 1 ∨ other Y w = 1 := by omega
  rcases k with k|k
  · exact transition_cancel p q (by decide : X ≠ one) k
  exact transition_cancel p q (by decide : Y ≠ one) k

theorem transition_two (p q : Perm I) (h : weight w ≤ 2) :
    transition p q w = transition q p w := by
  have k := split_weight (a := Y) (by decide) w
  by_cases small : weight w = 1
  · rw [transition_one _ _ small,transition_one _ _ small]
  by_cases odd : other Y w = 1
  · rw [transition_cancel _ _ (by decide : Y ≠ one) odd,
      transition_cancel _ _ (by decide : Y ≠ one) odd]
  have even : (-1:ℂ)^occurs Y w = 1 := by
    have y : occurs Y w = 0 ∨ occurs Y w = 2 := by omega
    rcases y with y|y <;> norm_num [y]
  rw [transition,transition,Circle.form_reverse w (Bonds.bond p) (Bonds.bond q)]
  simp only [form,map_sum,map_mul,Star.bond_real,matrix_conj,even,one_mul]

theorem zero_weight {J : Type*} [Fintype J] {v : Quantum.Word J} (h : weight v = 0) :
    v = fun _ => one := by
  funext i
  by_contra bad
  have m : i ∈ univ.filter (fun k => v k ≠ one) := mem_filter.mpr ⟨mem_univ i,bad⟩
  rw [card_eq_zero.mp h] at m
  exact notMem_empty _ m

assert_kernel_only transition_one
assert_kernel_only transition_two
end
end TetraStereo.Clar.Six
