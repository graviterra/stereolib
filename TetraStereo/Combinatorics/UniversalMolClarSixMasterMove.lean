import TetraStereo.Combinatorics.UniversalMolClarSixMasterWindow

/-! # Approaching an imaginary anchor through upper square roots
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {T : Finset ℂ} {n r : ℕ} {x a : ℝ} {q : ℂ}

theorem root_close (h : 0 < q.im) (p : 0 < x)
    (e : dist q (ray x ^ 2) < a*x) : dist (root q) (ray x) < a := by
  have v : x ≤ ‖root q + ray x‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.add_im,ray_im]
    exact (le_add_of_nonneg_left (root_above h).le).trans (le_abs_self _)
  rw [dist_eq_norm] at e ⊢
  apply lt_of_mul_lt_mul_right _ p.le
  refine (mul_le_mul_of_nonneg_left v (norm_nonneg _)).trans_lt ?_
  rw [←norm_mul,show (root q - ray x)*(root q + ray x) = (root q)^2-(ray x)^2 by ring,root_square]
  exact e

theorem displaced (w : Seed r T) (e : n ≤ 2*r) :
    ∃ q : ℂ, root q ∈ permitted n T ∧ 0 < q.im ∧ q ∉ T ∧
      ∀ t ∈ T, Flexible r (insert q (T.erase t)) := by
  obtain ⟨b,d,m⟩ := w.ready
  let x := min 1 b / 2
  have p : 0 < x := by unfold x;positivity
  have f : x < min 1 b := half_lt_self (by positivity)
  have u := f.trans_le (min_le_left _ _)
  have t : ‖ray x ^ 2‖ < b := by
    rw [norm_pow,ray_norm x p,sq]
    exact (mul_lt_of_lt_one_right p u).trans (f.trans_le (min_le_right _ _))
  obtain ⟨a,i,j⟩ := Metric.isOpen_iff.mp (permitted_open n T) _ (permitted_ray w e p u)
  have o : 0 < min (a*x) (b-‖ray x ^ 2‖) := lt_min (mul_pos i p) (sub_pos.mpr t)
  obtain ⟨q,h,v,y,g⟩ := extend_upper w.general _ (ray_sq x) o
  obtain ⟨l,k⟩ := lt_min_iff.mp (Metric.mem_ball.mp h)
  have s : ‖q‖ < b := by
    rw [dist_eq_norm] at k
    linarith [norm_sub_norm_le q (ray x ^ 2)]
  exact ⟨q,j (Metric.mem_ball.mpr (root_close v p l)),v,y,m q s v y g⟩

assert_kernel_only root_close
assert_kernel_only displaced
end
end TetraStereo.Clar.Six.Master
