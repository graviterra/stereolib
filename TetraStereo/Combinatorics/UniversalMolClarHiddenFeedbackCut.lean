import TetraStereo.Combinatorics.UniversalMolClarHiddenSeparator

/-! # Binary cuts for partially observed likelihood pairs -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {r : Bool} {x y : ℝ}

namespace Feedback

def atom (j c : Bool) : ℝ := if j = c then 1 else 0

theorem atom_dist (j : Bool) : Distribution (atom j) := by
  cases j <;> constructor
  all_goals first | intro c; cases c <;> norm_num [atom] | norm_num [atom]

def tag (x y : ℝ) : Bool := if x ≤ 3/5*y then false else true

def edge (r : Bool) (x y : ℝ) (c : Bool) :=
  (if c then x-3/5*y else peak r*y-x) / (peak r-3/5)

def cut (r : Bool) (x y : ℝ) (b c : Bool) :=
  if x ≤ 3/5*y ∨ peak r*y ≤ x then (if b then y else x) * atom (tag x y) c
  else if b then edge r x y c else ratioAt r c * edge r x y c

theorem cut_root (r b c : Bool) : cut r 1 1 b c = flipLaw r b c := by
  cases r <;> cases b <;> cases c <;> norm_num [cut,peak,edge,ratioAt,high,flipLaw]

theorem cut_total (r b : Bool) (x y : ℝ) :
    ∑ c, cut r x y b c = if b then y else x := by
  by_cases e : x ≤ 3/5*y ∨ peak r*y ≤ x
  · simp only [cut,if_pos e,←mul_sum,(atom_dist _).2,mul_one]
  cases r <;> cases b <;> simp only [cut,if_neg e] <;> norm_num [edge,ratioAt,peak] <;> ring

theorem cut_nonneg (r b c : Bool) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cut r x y b c := by
  by_cases e : x ≤ 3/5*y ∨ peak r*y ≤ x
  · rw [cut,if_pos e]
    exact mul_nonneg (by split <;> assumption) ((atom_dist _).1 c)
  rw [cut,if_neg e]
  have h : 0 ≤ edge r x y c := by
    push_neg at e
    apply div_nonneg _ (by linarith [peak_gt r])
    split <;> linarith
  split
  · exact h
  exact mul_nonneg (ratioAt_pos r c).le h

theorem cut_gap (r : Bool) (x y : ℝ) :
    Separated r (cut r x y false) (cut r x y true) := by
  intro c
  simp only [cut,Bool.false_eq_true,if_true,if_false]
  split
  · rename_i e
    rw [←mul_assoc,←mul_assoc]
    exact e.imp (fun l => mul_le_mul_of_nonneg_right l ((atom_dist _).1 c))
      (fun u => mul_le_mul_of_nonneg_right u ((atom_dist _).1 c))
  cases c
  · exact Or.inl le_rfl
  exact Or.inr le_rfl

assert_kernel_only cut_root
assert_kernel_only cut_total
assert_kernel_only cut_nonneg
assert_kernel_only cut_gap

end Feedback

end
end TetraStereo.Clar.Hidden
