import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import TetraStereo.Combinatorics.ContactAdamantane

/-!
# Optimal bridge stability for the once-subdivided tetrahedron

The four original sites p, q, r, s are centred. Bridge sites x, y, z,
u, v, w correspond to pairs pq, pr, ps, qr, qs, rs in that order.
No distance bounds, nondegeneracy or ambient dimension are assumed.
-/

namespace TetraStereo.Combinatorics.HexagonStress

open ContactAdamantane
open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Four times the sum of the twelve squared bond lengths minus the sum of
the eighteen squared distances across the angles. -/
def stress (p q r s x y z u v w : V) : ℝ :=
  4 * (‖x-p‖^2 + ‖y-p‖^2 + ‖z-p‖^2 +
       ‖x-q‖^2 + ‖u-q‖^2 + ‖v-q‖^2 +
       ‖y-r‖^2 + ‖u-r‖^2 + ‖w-r‖^2 +
       ‖z-s‖^2 + ‖v-s‖^2 + ‖w-s‖^2) -
  (‖p-q‖^2 + ‖p-r‖^2 + ‖p-s‖^2 + ‖q-r‖^2 + ‖q-s‖^2 + ‖r-s‖^2 +
   ‖x-y‖^2 + ‖x-z‖^2 + ‖y-z‖^2 + ‖x-u‖^2 + ‖x-v‖^2 + ‖u-v‖^2 +
   ‖y-u‖^2 + ‖y-w‖^2 + ‖u-w‖^2 + ‖z-v‖^2 + ‖z-w‖^2 + ‖v-w‖^2)

/-- The four vertex sums, plus two copies of each individual residual square. -/
def energy (a b c d e f : V) : ℝ :=
  ‖a+b+c‖^2 + ‖a+d+e‖^2 + ‖b+d+f‖^2 + ‖c+e+f‖^2 +
  2 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2 + ‖e‖^2 + ‖f‖^2)

omit [InnerProductSpace ℝ V] in
private theorem incident_sum (p q r s x y z : V) (center : p + q + r + s = 0) :
    x-(p+q) + (y-(p+r)) + (z-(p+s)) = x+y+z-(p+p) := by
  rw [show x-(p+q) + (y-(p+r)) + (z-(p+s)) =
    x+y+z-(p+p) - (p+q+r+s) by module, center, sub_zero]

/-- The metric stress is exactly a positive definite form on bridge errors. -/
theorem stress_identity (p q r s x y z u v w : V) (center : p + q + r + s = 0) :
    stress p q r s x y z u v w =
    energy (x-(p+q)) (y-(p+r)) (z-(p+s)) (u-(q+r)) (v-(q+s)) (w-(r+s)) := by
  have cq := (show q + p + r + s = p + q + r + s by ac_rfl).trans center
  have cr := (show r + p + q + s = p + q + r + s by ac_rfl).trans center
  have cs := (show s + p + q + r = p + q + r + s by ac_rfl).trans center
  have eq := corner_identity q p r s x u v cq
  have er := corner_identity r p q s y u w cr
  have es := corner_identity s p q r z v w cs
  have tq := incident_sum q p r s x u v cq
  have tr := incident_sum r p q s y u w cr
  have ts := incident_sum s p q r z v w cs
  rw [add_comm q p] at eq tq
  rw [add_comm r p, add_comm r q] at er tr
  rw [add_comm s p, add_comm s q, add_comm s r] at es ts
  unfold stress energy
  rw [incident_sum p q r s x y z center, tq, tr, ts]
  linarith only [corner_identity p q r s x y z center, eq, er, es,
    opposite_sum p q r s center]

/-- Completing the square at the constrained first bridge. The residual
on the right is another copy of the same positive definite form. -/
theorem square_completion (a b c d e f : V) :
    5 * energy a b c d e f =
    16 * ‖a‖^2 +
      5 * energy 0 (b+(1/5:ℝ) • a) (c+(1/5:ℝ) • a) (d+(1/5:ℝ) • a)
        (e+(1/5:ℝ) • a) (f-(1/5:ℝ) • a) := by
  simp only [energy, zero_add, norm_zero, norm_add_sq_real, norm_sub_sq_real,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5),
    inner_add_left, inner_add_right, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm]
  ring

omit [InnerProductSpace ℝ V] in
theorem energy_nonneg (a b c d e f : V) : 0 ≤ energy a b c d e f := by
  unfold energy
  positivity

omit [InnerProductSpace ℝ V] in
theorem vanishing (b c d e f : V) :
    energy 0 b c d e f = 0 ↔ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  constructor
  · intro h
    unfold energy at h
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      apply norm_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
      linarith only [h, sq_nonneg ‖(0:V)+b+c‖, sq_nonneg ‖(0:V)+d+e‖,
        sq_nonneg ‖b+d+f‖, sq_nonneg ‖c+e+f‖, sq_nonneg ‖(0:V)‖,
        sq_nonneg ‖b‖, sq_nonneg ‖c‖, sq_nonneg ‖d‖, sq_nonneg ‖e‖, sq_nonneg ‖f‖]
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    simp [energy]

theorem stability (p q r s x y z u v w : V) (center : p + q + r + s = 0) :
    16 * ‖x-(p+q)‖^2 ≤ 5 * stress p q r s x y z u v w := by
  rw [stress_identity p q r s x y z u v w center, square_completion]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (energy_nonneg ..))

/-- Equality fixes all five other residuals, including their signs. -/
theorem extremizers (a b c d e f : V) :
    16 * ‖a‖^2 = 5 * energy a b c d e f ↔
      b = -((1/5:ℝ) • a) ∧ c = -((1/5:ℝ) • a) ∧
      d = -((1/5:ℝ) • a) ∧ e = -((1/5:ℝ) • a) ∧ f = (1/5:ℝ) • a := by
  rw [square_completion]
  simp only [eq_comm (a := 16 * ‖a‖^2), add_eq_left, mul_eq_zero,
    vanishing, add_eq_zero_iff_eq_neg, sub_eq_zero]
  norm_num

/-- Every nonzero bridge error attains the bound for suitable positions
of the five remaining bridges, with the four original sites fixed. -/
theorem sharp (p q r s a : V) (center : p + q + r + s = 0) (ha : a ≠ 0) :
    ∃ x y z u v w : V, x - (p+q) = a ∧
      0 < stress p q r s x y z u v w ∧
      16 * ‖a‖^2 = 5 * stress p q r s x y z u v w := by
  let g := (1/5:ℝ) • a
  refine ⟨a+(p+q), -g+(p+r), -g+(p+s), -g+(q+r), -g+(q+s), g+(r+s), ?_⟩
  rw [stress_identity _ _ _ _ _ _ _ _ _ _ center]
  simp only [add_sub_cancel_right]
  have he := (extremizers a (-g) (-g) (-g) (-g) g).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨True.intro, by linarith only [he, sq_pos_of_pos (norm_pos_iff.mpr ha)], he⟩

assert_kernel_only stress_identity
assert_kernel_only square_completion
assert_kernel_only energy_nonneg
assert_kernel_only vanishing
assert_kernel_only stability
assert_kernel_only extremizers
assert_kernel_only sharp

end

end TetraStereo.Combinatorics.HexagonStress
