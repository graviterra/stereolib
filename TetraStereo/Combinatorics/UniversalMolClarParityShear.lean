import TetraStereo.Combinatorics.UniversalMolClarParityDeform

/-! # Small changes of the distinguished ray

An elementary shear sends a direction close to a coordinate vector
to that coordinate vector. Its error bound allows the preceding
degree argument to work with a variable ray.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter
open scoped Classical Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {j : ι} {s w v : Space ι}

def axis (j : ι) : Space ι := fun i => if i = j then 1 else 0

def shear (j : ι) (s w : Space ι) : Space ι := w - (w j / s j) • (s - axis j)

omit [Fintype ι] in
theorem shear_cont (j : ι) (s : Space ι) : Continuous (shear j s) := by
  unfold shear
  fun_prop

theorem near_pos (near : ‖s - axis j‖ < 1 / 8) : 1 / 2 < s j := by
  have p := (norm_le_pi_norm (s - axis j) j).trans_lt near
  simp only [Real.norm_eq_abs,Pi.sub_apply,axis,ite_true,abs_lt] at p
  linarith [p.1]

omit [Fintype ι] in
theorem shear_self (p : 0 < s j) (w : Space ι) : shear j s w j = w j / s j := by
  simp only [shear,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,axis,ite_true]
  field_simp
  ring

omit [Fintype ι] in
theorem shear_ray (p : 0 < s j) (m : Ray j (shear j s w)) :
    w j / s j ≤ 0 ∧ w = (w j / s j) • s := by
  refine ⟨(shear_self p w) ▸ m.1,?_⟩
  funext i
  by_cases e : i = j
  · subst i
    exact (div_mul_cancel₀ (w j) p.ne').symm
  have u := m.2 i e
  simp only [shear,Pi.sub_apply,Pi.smul_apply,axis,if_neg e,sub_zero] at u
  exact sub_eq_zero.mp u

omit [Fintype ι] in
theorem shear_zero (p : 0 < s j) (k : shear j s w = 0) : w = 0 := by
  have f : w j / s j = 0 := by rw [←shear_self p w,k];rfl
  rw [(shear_ray (w := w) p (by rw [k];exact ⟨le_rfl,fun _ _ => rfl⟩)).2,f,zero_smul]

theorem shear_close (near : ‖s - axis j‖ < 1 / 8)
    (u : ‖w - v‖ ≤ (1/4) * ‖v‖) (p : 0 < ‖v‖) : ‖shear j s w - v‖ < ‖v‖ := by
  have h := near_pos near
  have c : 0 < s j := by linarith
  have b : ‖w j / s j‖ ≤ 2 * ‖w‖ := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos c,div_le_iff₀ c]
    have d := norm_le_pi_norm w j
    rw [Real.norm_eq_abs] at d
    nlinarith [norm_nonneg w]
  have t := norm_add_le (w - v) v
  rw [sub_add_cancel] at t
  have d := mul_le_mul b near.le (norm_nonneg _) (by positivity)
  unfold shear
  rw [sub_right_comm]
  apply lt_of_le_of_lt (norm_sub_le ..)
  rw [norm_smul]
  linarith

assert_kernel_only shear_close
end
end TetraStereo.Clar.Parity
