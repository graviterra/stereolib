import TetraStereo.Combinatorics.UniversalMolClarSixDoubleSecond

/-! # Small and large imaginary displacements with algebraically fresh squares
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {S : Finset ℂ} {d x : ℝ} {A B : Set ℂ}

theorem choose_probe (g : Generic S) (p : 0 < x) (u : IsOpen A) (v : ray x ∈ A)
    (t : IsOpen B) (w : ray x^2 ∈ B) : ∃ q : ℂ, Fresh S q ∧ root q ∈ A ∧ q ∈ B := by
  obtain ⟨a,r,e⟩ := Metric.isOpen_iff.mp u _ v
  obtain ⟨b,h,c⟩ := Metric.isOpen_iff.mp t _ w
  have o : 0 < min (a*x) b := lt_min (mul_pos r p) h
  obtain ⟨q,j,l,y,z⟩ := extend_upper g _ (ray_sq x) o
  obtain ⟨k,i⟩ := lt_min_iff.mp (Metric.mem_ball.mp j)
  exact ⟨q,⟨l,y,z⟩,e (Metric.mem_ball.mpr (root_close l p k)),c (Metric.mem_ball.mpr i)⟩

theorem choose_low (g : Generic S) (p : 0 < x) (u : IsOpen A) (v : ray x ∈ A)
    (w : x^2 < d) : ∃ q : ℂ, Fresh S q ∧ root q ∈ A ∧ ‖q‖ < d := by
  refine choose_probe g p u v (isOpen_lt continuous_norm continuous_const) ?_
  change ‖ray x ^ 2‖ < d
  rwa [norm_pow,ray_norm _ p]

theorem choose_high (g : Generic S) (p : 0 < x) (u : IsOpen A) (v : ray x ∈ A)
    (b : 0 < d) (w : d⁻¹ < x^2) : ∃ q : ℂ, Fresh S q ∧ root q ∈ A ∧ ‖q⁻¹‖ < d := by
  have t : IsOpen {z : ℂ | d⁻¹ < ‖z‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨q,h,r,e⟩ := choose_probe g p u v t (by
    change d⁻¹ < ‖ray x ^ 2‖
    rwa [norm_pow,ray_norm _ p])
  exact ⟨q,h,r,by rw [norm_inv];exact inv_lt_of_inv_lt₀ b e⟩

theorem small_ray (p : 0 < d) : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ x^2 < d := by
  let x := min 1 d / 2
  have b : 0 < x := by unfold x;positivity
  have f : x < min 1 d := half_lt_self (by positivity)
  have u := f.trans_le (min_le_left _ _)
  exact ⟨x,b,u,by rw [sq];exact (mul_lt_of_lt_one_right b u).trans (f.trans_le (min_le_right _ _))⟩

theorem large_ray (n : ℕ) (d : ℝ) : ∃ x : ℝ, 1 < x ∧ n < x ∧ d⁻¹ < x^2 := by
  obtain ⟨x,u⟩ := exists_gt (max (max 1 (n:ℝ)) d⁻¹)
  obtain ⟨⟨p,q⟩,t⟩ := (max_lt_iff.trans (and_congr_left' max_lt_iff)).mp u
  exact ⟨x,p,q,by rw [sq];exact t.trans (lt_mul_of_one_lt_right (zero_lt_one.trans p) p)⟩

assert_kernel_only choose_low
assert_kernel_only choose_high
end
end TetraStereo.Clar.Six.Double
