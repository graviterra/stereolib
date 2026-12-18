import TetraStereo.Combinatorics.UniversalMolClarSixEightCorrect

/-! # Four upper-half-plane points and a movable fifth constraint
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial

def oneZ : ℂ := ⟨0,Real.sqrt 2⟩
def twoZ : ℂ := ⟨-1,Real.sqrt 2⟩
def threeZ : ℂ := ⟨0,Real.sqrt 3⟩
def fourZ : ℂ := ⟨1,Real.sqrt 3⟩

def points (z : ℂ) : Five := ![z,oneZ,twoZ,threeZ,fourZ]

def rows (a b c d e f : ℝ) : Fin 5 → ℝ :=
  ![a - 2*b + 3*c + d - 2*e + f,
    a - 2*c + 2*d + 4*f,
    a - 2*b + c + 3*d - 6*e + 9*f,
    a - 3*c + 3*d + 9*f,
    a + 2*b + 4*d + 8*e + 16*f]

theorem point_cont : Continuous points := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  all_goals exact continuous_const

theorem points_test (P Q : ℂ[X]) (i : Fin 5) :
    test P Q (points (-1) i) =
      rows (w P Q 0 1) (w P Q 0 2) (w P Q 0 3) (w P Q 1 2)
        (w P Q 1 3) (w P Q 2 3) i := by
  have t : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have u : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> norm_num [test,points,row,rows,oneZ,twoZ,threeZ,fourZ,
    Complex.normSq_apply,t,u] <;> ring

theorem definite {x y : ℝ} (a b c : ℝ) (p : 0 < a) (h : 0 < 4*a*c-b^2)
    (q : a*x^2 + b*x*y + c*y^2 = 0) : x = 0 ∧ y = 0 := by
  have t : (2*a*x + b*y)^2 + (4*a*c-b^2)*y^2 = 0 := by
    linear_combination 4*a*q
  have l : y = 0 := by
    by_contra e
    have r := mul_pos h (sq_pos_of_ne_zero e)
    linarith [sq_nonneg (2*a*x+b*y)]
  refine ⟨?_,l⟩
  by_contra e
  have r := mul_pos p (sq_pos_of_ne_zero e)
  rw [l,mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at q
  exact r.ne' q

assert_kernel_only points_test
assert_kernel_only definite
end
end TetraStereo.Clar.Six.Eight
