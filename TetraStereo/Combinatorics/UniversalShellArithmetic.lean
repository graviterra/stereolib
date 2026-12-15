import TetraStereo.Combinatorics.UniversalSyntax
import TetraStereo.Combinatorics.UniversalShellModel

/-!
# Polynomial coordinates for the contact comparisons

The expression tree uses only integral literals. For mixed and hydrogen
contacts it constructs the separation directly in picometres, with the
hydrogen offset given by 109 times a unit ray.
-/

namespace TetraStereo.Combinatorics.UniversalShell

open HexagonCage HexagonHydrogen HexagonStrip
open scoped InnerProductSpace

open Universal

variable {α : Type}

def dot3 (x y : Vec α) : Expr α := x 0 * y 0 + x 1 * y 1 + x 2 * y 2
def sq3 (x : Vec α) : Expr α := dot3 x x

def diff (x y : Vec α) : Vec α := fun k => x k - y k
def sum3 (x y : Vec α) : Vec α := fun k => x k + y k
def same (x y : Vec α) : Formula α := .eq (sq3 (diff x y)) 0
def tetra3 (x y : Vec α) : Formula α := .eq (3 * dot3 x y) (-1)

def carbonPM (x : Vec α) : Vec α := fun k => 154 * x k
def tipPM (x u : Vec α) : Vec α := fun k => 154 * x k + 109 * u k

def ccExpr (x y : Vec α) : Expr α := sq3 (diff (carbonPM x) (carbonPM y))
def chExpr (x u y : Vec α) : Expr α := sq3 (diff (tipPM x u) (carbonPM y))
def hhExpr (x u y v : Vec α) : Expr α := sq3 (diff (tipPM x u) (tipPM y v))

variable (ρ : α → ℝ) (x y u v : Vec α)

theorem eval_dot3 :
    (dot3 x y).eval ρ = ⟪Vec.realize ρ x,Vec.realize ρ y⟫_ℝ := by
  simp [dot3,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem eval_sq3 : (sq3 x).eval ρ = ‖Vec.realize ρ x‖^2 := by
  rw [sq3,eval_dot3,real_inner_self_eq_norm_sq]

theorem eval_diff : Vec.realize ρ (diff x y) = Vec.realize ρ x - Vec.realize ρ y := by
  ext i
  simp [diff]

theorem eval_sum3 : Vec.realize ρ (sum3 x y) = Vec.realize ρ x + Vec.realize ρ y := by
  ext i
  simp [sum3]

theorem holds_same : (same x y).Holds ρ ↔ Vec.realize ρ x = Vec.realize ρ y := by
  simp [same,eval_sq3,eval_diff,sub_eq_zero]

theorem holds_tetra3 :
    (tetra3 x y).Holds ρ ↔ ⟪Vec.realize ρ x,Vec.realize ρ y⟫_ℝ = -1/3 := by
  simp [tetra3,eval_dot3]
  constructor <;> intro h <;> linarith only [h]

theorem eval_carbonPM : Vec.realize ρ (carbonPM x) = (154:ℝ) • Vec.realize ρ x := by
  ext i
  simp [carbonPM]

theorem eval_tipPM :
    Vec.realize ρ (tipPM x u) = (154:ℝ) • tip (Vec.realize ρ x) (Vec.realize ρ u) := by
  ext i
  simp [tipPM,tip]
  ring

theorem eval_ccExpr :
    (ccExpr x y).eval ρ = gap (Vec.realize ρ x) (Vec.realize ρ y) := by
  rw [ccExpr,eval_sq3,eval_diff,eval_carbonPM,eval_carbonPM,gap,smul_sub]

theorem eval_chExpr :
    (chExpr x u y).eval ρ = gap (tip (Vec.realize ρ x) (Vec.realize ρ u)) (Vec.realize ρ y) := by
  rw [chExpr,eval_sq3,eval_diff,eval_tipPM,eval_carbonPM,gap,smul_sub]

theorem eval_hhExpr :
    (hhExpr x u y v).eval ρ = gap (tip (Vec.realize ρ x) (Vec.realize ρ u))
      (tip (Vec.realize ρ y) (Vec.realize ρ v)) := by
  rw [hhExpr,eval_sq3,eval_diff,eval_tipPM,eval_tipPM,gap,smul_sub]

assert_kernel_only holds_same
assert_kernel_only holds_tetra3
assert_kernel_only eval_sq3
assert_kernel_only eval_ccExpr
assert_kernel_only eval_chExpr
assert_kernel_only eval_hhExpr

end TetraStereo.Combinatorics.UniversalShell
