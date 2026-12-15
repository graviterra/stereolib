import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import TetraStereo.Combinatorics.HexagonStrip

/-! # Coordinates for four rail directions in the strip

The scale is 1/√3. In units of this scale, the two central directions
are (1,1,1) and (−1,1,1). The common rung axis is (0,−1,1).
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

open scoped InnerProductSpace

namespace Four

private def r : ℝ := Real.sqrt (1 / 3)

def t : V := !₂[0,-r,r]

def dir : ℕ → V
  | 0 => !₂[5*r/3, r/(-3), r/(-3)]
  | 1 => !₂[r,r,r]
  | 2 => !₂[-r,r,r]
  | _ => !₂[-5*r/3, r/(-3), r/(-3)]

private theorem r_sq : r ^ 2 = 1 / 3 :=
  Real.sq_sqrt (by norm_num)

private theorem third (x y z : ℝ) : ![x,y,z] (2 : Fin 3) = z := rfl

theorem t_sq : ‖t‖ ^ 2 = 2 / 3 := by
  rw [EuclideanSpace.norm_sq_eq]
  norm_num [t, Fin.sum_univ_three, third, Real.norm_eq_abs, sq_abs, r_sq]

theorem ortho : ∀ i < 4, ⟪dir i, t⟫_ℝ = 0 := by
  intro i hi
  interval_cases i <;>
    norm_num [dir, t, PiLp.inner_apply, Fin.sum_univ_three, third]

set_option maxHeartbeats 800000 in
theorem dot : ∀ i < 4, ∀ j < 4, ⟪dir i, dir j⟫_ℝ =
    (if i=j then 1 else if i+1=j ∨ j+1=i then 1/3
      else if i+2=j ∨ j+2=i then -7/9 else -23/27) := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    norm_num [dir, PiLp.inner_apply, Fin.sum_univ_three, third, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] <;>
    linarith only [r_sq]

set_option maxHeartbeats 800000 in
theorem orientation (i j : ℕ) (hi : i < 4) (hj : j < 4)
    (h : i+1=j ∨ j+1=i) :
    decide (0 < det (-(dir i)) (dir j) ((1/2:ℝ) • (dir i - dir j) - t)) =
    decide (i < j) := by
  have hp : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hdir : det (-(dir i)) (dir j) ((1/2:ℝ) • (dir i - dir j) - t) =
      if i < j then 4 * r^3 else -(4 * r^3) := by
    rcases h with h|h
    · subst j
      interval_cases i <;> try omega
      all_goals norm_num [det, dir, t, third]; ring
    · subst i
      interval_cases j <;> try omega
      all_goals norm_num [det, dir, t, third]; ring
  have pos : 0 < 4 * r^3 := mul_pos (by norm_num) (pow_pos hp 3)
  simp only [decide_eq_decide, hdir]
  by_cases hij : i < j
  · simp [hij, pos]
  · simp [hij, pos.le]

end Four

end

end TetraStereo.Combinatorics.HexagonStrip
