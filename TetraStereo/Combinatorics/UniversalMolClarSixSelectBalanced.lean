import TetraStereo.Combinatorics.UniversalMolClarSixSelectBlind

/-! # A fixed one-axis fiber forcing orthogonal rivals for every scalar query
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

theorem root_mass : ∑ s : State, Complex.normSq (root s) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,←Bonds.bond_norm P.val,form_eye]
  exact sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self

theorem branch_mass : ∑ s : State, Complex.normSq (branch s) = 15/8 := by
  have h (s : State) : Complex.normSq (Circle.unscaled 1 s) =
      Complex.normSq (root s) + Complex.normSq (branch s) := by
    have t : Circle.unscaled 1 s = root s + 1 * branch s := rfl
    rw [t,one_mul]
    rcases disjoint s with a|a <;> simp [a]
  have k := (Circle.normalization 1 (by simp)).1
  simp only [h,sum_add_distrib,root_mass] at k
  linarith

theorem state_energy (x y : ℂ) :
    energy (vector (state x y)) = Complex.normSq x + Complex.normSq y * (15/8) := by
  have h (s : State) : Complex.normSq (state x y s) =
      Complex.normSq x * Complex.normSq (root s) + Complex.normSq y * Complex.normSq (branch s) := by
    rw [state_apply]
    rcases disjoint s with a|a <;> simp [a]
  simp only [energy,vector,Fintype.sum_unique,h,sum_add_distrib,←mul_sum,
    root_mass,branch_mass,mul_one]

theorem opposite (x y : ℂ) : form (state x y) (state x (-y)) eye =
    (Complex.normSq x : ℂ) - Complex.normSq y * (15/8) := by
  have h (s : State) : conj (state x y s) * state x (-y) s =
      (Complex.normSq x : ℂ) * Complex.normSq (root s) -
      (Complex.normSq y : ℂ) * Complex.normSq (branch s) := by
    rw [state_apply,state_apply]
    rcases disjoint s with a|a <;> simp [a,Complex.normSq_eq_conj_mul_self] <;> ring
  simp only [form_eye,h,sum_sub_distrib,←mul_sum,←Complex.ofReal_sum,root_mass,branch_mass]
  norm_num

def middle : State → ℂ := state (Real.sqrt (1/2)) (Real.sqrt (4/15))

theorem orthogonal_blind :
    Support.Drawn G.edge (vector middle) ∧ energy (vector middle) = 1 ∧
    ∀ L : Reading, ∃ f g : State → ℂ, Support.Drawn G.edge (vector f) ∧
      Support.Drawn G.edge (vector g) ∧ energy (vector f) = 1 ∧ energy (vector g) = 1 ∧
      SameZ (vector middle) (vector f) ∧ SameZ (vector middle) (vector g) ∧
      form f g eye = 0 ∧ gram (vector f) ≠ gram (vector g) ∧ L (gram (vector f)) = L (gram (vector g)) := by
  let x : ℂ := Real.sqrt (1/2)
  let y : ℂ := Real.sqrt (4/15)
  have a : Complex.normSq x = 1/2 := by rw [Complex.normSq_ofReal,Real.mul_self_sqrt (by norm_num)]
  have b : Complex.normSq y = 4/15 := by rw [Complex.normSq_ofReal,Real.mul_self_sqrt (by norm_num)]
  have nx : x ≠ 0 := Complex.normSq_pos.mp (by rw [a]; norm_num)
  have ny : y ≠ 0 := Complex.normSq_pos.mp (by rw [b]; norm_num)
  have n : energy (vector middle) = 1 := by
    change energy (vector (state x y)) = 1
    norm_num [state_energy,a,b]
  refine ⟨state_drawn _ _,n,fun L => ?_⟩
  obtain ⟨v,h,e⟩ := blind nx ny L
  have m := (pure_fiber (x := x) (y := y) (g := state x v)).mpr ⟨x,v,rfl,rfl,h⟩
  have t := (pure_fiber (x := x) (y := y) (g := state x (-v))).mpr
    ⟨x,-v,rfl,rfl,by rwa [Complex.normSq_neg]⟩
  have nv : v ≠ 0 := Complex.normSq_pos.mp (by rw [h,b]; norm_num)
  exact ⟨_,_,state_drawn _ _,state_drawn _ _,(same_energy m.2).symm.trans n,
    (same_energy t.2).symm.trans n,m.2,t.2,by norm_num [opposite,h,a,b],(antipodes nx nv).2,e⟩

assert_kernel_only state_energy
assert_kernel_only opposite
assert_kernel_only orthogonal_blind
end
end TetraStereo.Clar.Patch50.Rigidity
