import TetraStereo.Combinatorics.UniversalMolClarSixBetheAngle

/-! # Distinct real roots of the logarithmic Bethe equations
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Real
variable {a : ℕ}

def interaction (y : Fin a → ℝ) (x : ℝ) := ∑ j, angle ((x - y j) / 2)

def residual (t : Fin (2*a) → ℝ) (y : Fin a → ℝ) (i : Fin a) :=
  field t (y i) - interaction y (y i) - (i.val * π + π/2)

theorem interaction_bounds (y : Fin a → ℝ) (x : ℝ) :
    0 ≤ interaction y x ∧ interaction y x ≤ a * π := by
  refine ⟨sum_nonneg fun _ _ => (angle_left _).le,?_⟩
  calc interaction y x
    _ ≤ ∑ _ : Fin a, π := sum_le_sum fun _ _ => (angle_right _).le
    _ = _ := by simp

theorem residual_cont (t : Fin (2*a) → ℝ) : Continuous (residual t) := by
  apply continuous_pi
  intro i
  exact ((continuous_finset_sum _ fun j _ =>
    angle_cont.comp ((continuous_apply i).sub (continuous_const (y := t j)))).sub
    (continuous_finset_sum _ fun j _ =>
      angle_cont.comp (((continuous_apply i).sub (continuous_apply j)).div_const 2))).sub
        continuous_const

theorem balance (t : Fin (2*a) → ℝ) : ∃ y, ∀ i, residual t y i = 0 := by
  obtain ⟨B,p,q,r⟩ := distant t
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at r
  apply miranda (residual_cont t) p
  · intro y i e
    have h : (i.val : ℝ) + 1 ≤ a := by exact_mod_cast i.isLt
    have k := mul_le_mul_of_nonneg_right h pi_pos.le
    rw [residual,e]
    linarith [(interaction_bounds y (-B)).2]
  intro y i e
  have u : 0 ≤ (i.val : ℝ) * π := mul_nonneg (Nat.cast_nonneg _) pi_pos.le
  rw [residual,e]
  linarith [(interaction_bounds y B).1]

theorem distinct {t : Fin (2*a) → ℝ} {y : Fin a → ℝ}
    (e : ∀ i, residual t y i = 0) : Function.Injective y := by
  intro i j h
  have v := e i
  rw [residual,h] at v
  have w := e j
  rw [residual] at w
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  apply mul_right_cancel₀ pi_pos.ne'
  linarith

assert_kernel_only balance
assert_kernel_only distinct
end
end TetraStereo.Clar.Six.Bethe
