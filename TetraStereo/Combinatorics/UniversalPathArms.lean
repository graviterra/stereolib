import TetraStereo.Combinatorics.UniversalPathHydrogen

/-! # Separating all nonincident bonds except the two opposing stars -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def dir (f : Bool) (i : Label) (e : Bool) := ray (left f i) (right f i) e
def tip (f : Bool) (r : ℝ) (i : Label) (e : Bool) := point f i + r • dir f i e

variable {r : ℝ} (f : Bool)

theorem short_arm (hr : r ∈ Set.Ioc (0:ℝ) (4/5)) (i : Label) (e : Bool)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖t • (tip f r i e - point f i)‖ < 1 := by
  rw [tip,add_sub_cancel_left,smul_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ht.1 hr.1.le)]
  have le : t*r ≤ 4/5 := (mul_le_of_le_one_left hr.1.le ht.2).trans hr.2
  have small : ‖dir f i e‖ < 5/4 := by
    have sq : ‖dir f i e‖^2 = 3/2 := (ray_ideal (neighbors f i) e).1
    nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right le (norm_nonneg (dir f i e)),small]

theorem arm_bond (hr : r ∈ Set.Ioc (0:ℝ) (4/5)) (i j : Label) (e : Bool)
    (n : i ≠ j) (m : i ≠ j+1) :
    Separated (point f i) (tip f r i e) (point f j) (point f (j+1)) := by
  intro t u ht hu same
  have avg (p q v : V) :
      ‖p + u • (q-p) - v‖^2 =
        (1-u)*‖p-v‖^2 + u*‖q-v‖^2 - u*(1-u)*‖p-q‖^2 := by
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm q p,real_inner_comm v p,real_inner_comm v q]
    ring
  have d := avg (point f j) (point f (j+1)) (point f i)
  rw [← same,add_sub_cancel_left,← D,← D,← D, edge] at d
  have h := short_arm f hr i e ht
  nlinarith only [d,mul_le_mul_of_nonneg_left (lower f j i n.symm) (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left (lower f _ _ m.symm) hu.1,sq_nonneg (u-1/2),
    sq_lt_sq' (by linarith [norm_nonneg (t • (tip f r i e - point f i))]) h]

theorem next_arm (hr : r ∈ Set.Ioc (0:ℝ) (4/5)) (i : Label) (e d : Bool) :
    Separated (point f i) (tip f r i e) (point f (i+1)) (tip f r (i+1) d) := by
  intro t u ht hu same
  have ne := short_arm f hr (i+1) d hu
  rw [← add_sub_cancel_left (point f (i+1)) (u • _), ← same, tip, add_sub_cancel_left,
    smul_smul, add_comm,add_sub_assoc,← neg_sub,← left,← sub_eq_add_neg] at ne
  have sq := sq_lt_sq' (by linarith [norm_nonneg ((t*r) • dir f i e - left f i)]) ne
  rw [norm_sub_sq_real,real_inner_comm,real_inner_smul_right,(neighbors f i).first,
    show ⟪left f i,dir f i e⟫_ℝ = -1/2 from (ray_ideal (neighbors f i) e).2.1] at sq
  nlinarith only [sq,sq_nonneg ‖(t*r) • dir f i e‖,mul_nonneg ht.1 hr.1.le]

theorem far_pairs (i j : Label) (ne : i ≠ j) (l : j ≠ i+1) (r : i ≠ j+1)
    (different : f = true ∨ ¬ ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0))) : 4 ≤ D f i j := by
  have cases8 : ∀ x y : Label, x ≠ y → y ≠ x+1 → x ≠ y+1 →
      y = x+2 ∨ y = x+3 ∨ y = x+4 ∨ x = y+2 ∨ x = y+3 := by decide +kernel
  have rev (x y : Label) : D f x y = D f y x := by rw [D,D,norm_sub_rev]
  have high (x : Label) : 4 ≤ third x := by
    unfold third
    split <;> simp only [a,b] <;> linarith [s_bounds.1,s_bounds.2]
  rcases cases8 i j ne l r with rfl|rfl|rfl|rfl|rfl
  · rw [angle]
  · rw [torsion]; exact high _
  · rw [opposite]
    split
    next key =>
      have yes : f = true := different.resolve_right (by rcases key with rfl|rfl <;> decide)
      rw [yes]
      simp only [a,z,if_true]
      nlinarith only [h_sq,s_sq,s_bounds.2]
    split
    · unfold b; nlinarith [s_bounds.1]
    norm_num
  · rw [rev,angle]
  rw [rev,torsion]; exact high _

theorem other_arms (hr : r ∈ Set.Ioc (0:ℝ) (4/5)) (i j : Label) (e d : Bool)
    (ne : i ≠ j) (different : f = true ∨ ¬ ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0))) :
    Separated (point f i) (tip f r i e) (point f j) (tip f r j d) := by
  by_cases l : j = i+1
  · subst j; exact next_arm f hr i e d
  by_cases k : i = j+1
  · subst i
    exact fun t u ht hu eq => next_arm f hr j d e u t hu ht eq.symm
  intro t u ht hu same
  have eq : point f i - point f j =
      u • (tip f r j d - point f j) - t • (tip f r i e - point f i) := by
    rw [sub_eq_sub_iff_add_eq_add, same,add_comm]
  have low := far_pairs f i j ne l k different
  rw [D,eq] at low
  have up := lt_of_le_of_lt (norm_sub_le _ _) (add_lt_add (short_arm f hr j d hu)
    (short_arm f hr i e ht))
  nlinarith [norm_nonneg (u • (tip f r j d - point f j) - t • (tip f r i e - point f i))]

assert_kernel_only arm_bond
assert_kernel_only other_arms

end
end TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
