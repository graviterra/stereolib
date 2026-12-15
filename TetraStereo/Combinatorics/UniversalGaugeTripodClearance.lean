import TetraStereo.Combinatorics.UniversalGaugeTripodLattice

/-!
# Empty open balls around diamond-lattice sites

A shortened arm cannot land on any lattice carbon. This holds throughout
rotation, without asking that the direction point to a lattice vacancy.
The statement concerns site coincidence, without a steric radius.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip

private theorem xyz (u v : V) :
    ‖u-v‖^2 = (u 0-v 0)^2 + (u 1-v 1)^2 + (u 2-v 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

private theorem even_gap {i j : ℤ} (ne : i ≠ j) :
    4 ≤ (2*(i:ℝ)-2*(j:ℝ))^2 := by
  have cmp : i+1 ≤ j ∨ j+1 ≤ i := by omega
  have r : (i:ℝ)+1 ≤ j ∨ (j:ℝ)+1 ≤ i := by exact_mod_cast cmp
  rcases r with h|h <;> nlinarith

private theorem odd_gap (i j : ℤ) :
    1 ≤ (2*(i:ℝ)-(2*(j:ℝ)+1))^2 := by
  have cmp : i ≤ j ∨ j+1 ≤ i := by omega
  have r : (i:ℝ) ≤ j ∨ (j:ℝ)+1 ≤ i := by exact_mod_cast cmp
  rcases r with h|h <;> nlinarith

theorem A_spacing {u v : Index} (ne : u ≠ v) : 3 ≤ ‖A u - A v‖^2 := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp (linear_injective.ne ne)
  have large : 4 ≤ (A u j - A v j)^2 := by rw [A_apply,A_apply]; exact even_gap h
  rw [xyz]
  have a := sq_nonneg (A u 0 - A v 0)
  have b := sq_nonneg (A u 1 - A v 1)
  have c := sq_nonneg (A u 2 - A v 2)
  fin_cases j <;> linarith!

theorem A_B_spacing (u p : Index) : 3 ≤ ‖A u - B p‖^2 := by
  have unit (j : Fin 3) : 1 ≤ (A u j - B p j)^2 := by
    rw [A_apply,B_apply]
    exact odd_gap _ _
  rw [xyz]
  linarith [unit 0,unit 1,unit 2]

theorem B_spacing {p q : Index} (ne : p ≠ q) : 3 ≤ ‖B p - B q‖^2 := by
  rw [B,B,add_sub_add_right_eq_sub]
  exact A_spacing ne

variable {d : V} {ρ : ℝ}

theorem arm_length (hd : ‖d‖^2 = 3) (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (u : Index) :
    ‖A u - (A u + ρ • d)‖^2 ∈ Set.Ioo (0:ℝ) 3 := by
  rw [← neg_sub,norm_neg,add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hd]
  have bound := mul_lt_of_lt_one_right hr.1 hr.2
  exact ⟨by have := hr.1; positivity,by nlinarith [hr.2]⟩

theorem free_arm_A (hd : ‖d‖^2 = 3) (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (u v : Index) :
    A u + ρ • d ≠ A v := by
  intro eq
  have h := arm_length hd hr u
  rw [eq] at h
  by_cases e : u = v
  · simpa [e] using h.1
  exact h.2.not_ge (A_spacing e)

theorem free_arm_B (hd : ‖d‖^2 = 3) (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (u p : Index) :
    A u + ρ • d ≠ B p := by
  intro eq
  have h := arm_length hd hr u
  rw [eq] at h
  exact h.2.not_ge (A_B_spacing u p)

assert_kernel_only A_spacing
assert_kernel_only A_B_spacing
assert_kernel_only B_spacing
assert_kernel_only arm_length
assert_kernel_only free_arm_A
assert_kernel_only free_arm_B
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
