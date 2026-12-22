import TetraStereo.Engine.RingRotorSplitMatrixCost
import Mathlib.Tactic.FinCases

/-! # The actual ordered product follows the signed angular recursion -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

def unit (x : ℝ) : Plane := WithLp.toLp 2 ![cos x,sin x]

lemma unit_length (x : ℝ) : ‖unit x‖ = 1 := by
  have he : ‖unit x‖^2 = 1 := by
    simp [unit,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  nlinarith [norm_nonneg (unit x)]

lemma unit_pair (p x : ℝ) : ⟪unit p,unit (p-x)⟫_ℝ = cos x := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply',conj_trivial]
  change cos p * cos (p-x) + sin p * sin (p-x) = cos x
  rw [← cos_sub,sub_sub_cancel]

lemma unit_update (ρ p x : ℝ) (hx : |x| ≤ 1/2) :
    ∃ t : ℝ, squeeze ρ (unit p) (unit (p-x)) = t • unit (p-bend ρ x) := by
  let t := cos x / cos (bend ρ x)
  have h₁ : t*cos (bend ρ x) = cos x := div_mul_cancel₀ _ (cos_arctan_pos _).ne'
  have hp : 0 < cos x := by
    nlinarith [one_sub_sq_div_two_le_cos (x := x),sq_abs x,abs_nonneg x]
  have h₂ : t*sin (bend ρ x) = ρ*sin x := by
    change cos x / cos (arctan (ρ*tan x)) * sin (arctan (ρ*tan x)) = _
    have hc := cos_arctan_pos (ρ*tan x)
    have hh : sin (arctan (ρ*tan x)) / cos (arctan (ρ*tan x)) = ρ*(sin x/cos x) :=
      (tan_eq_sin_div_cos _).symm.trans ((tan_arctan _).trans (congrArg (ρ*·) (tan_eq_sin_div_cos _)))
    field_simp at hh ⊢
    linarith
  refine ⟨t,?_⟩
  rw [squeeze,unit_pair]
  ext i
  fin_cases i
  · change ρ * cos (p-x) + (1-ρ)*cos x*cos p = t*cos (p-bend ρ x)
    rw [cos_sub,cos_sub]
    linear_combination - cos p * h₁ - sin p * h₂
  · change ρ * sin (p-x) + (1-ρ)*cos x*sin p = t*sin (p-bend ρ x)
    rw [sin_sub,sin_sub]
    linear_combination - sin p * h₁ + cos p * h₂

variable {S : Model (Fin 2)} {α σ : ℝ} {φ : ℕ → ℝ}
    (H : S.Planar ρ α σ (fun n => unit (φ n)))
include H

theorem aligned (m : ℕ) : ∃ a : Plane, a ≠ 0 ∧ S.P m a = unit (φ m) := by
  have hi : Function.Injective (S.P m).toLinearMap := by
    intro x y h
    apply sub_eq_zero.mp
    by_contra hn
    have hh := H.nonzero m hn
    change S.P m x = S.P m y at h
    rw [map_sub,h,sub_self,norm_zero] at hh
    exact lt_irrefl _ hh
  obtain ⟨a,ha⟩ := LinearMap.injective_iff_surjective.mp hi (unit (φ m))
  refine ⟨a,fun h => ?_,ha⟩
  rw [h,map_zero] at ha
  have he := unit_length (φ m)
  rw [← ha,norm_zero] at he
  exact zero_ne_one he

variable {G : Guide ρ δ} {m : ℕ} {a : Plane}
    (hm : G.Ready m) (hd : ∀ n, δ n = φ (n+1)-φ n) (ha : S.P m a = unit (φ m))
include hm hd ha

theorem follows (n : ℕ) (hn : m ≤ n) :
    ∃ t : ℝ, S.P n a = t • unit (φ n - theta ρ δ m n) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1,by rw [lag_start,sub_zero,one_smul,ha]⟩
  | succ n hn ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := unit_update ρ (φ n) _ ((Guide.lag_bound hm n).trans (hm n hn).1)
    refine ⟨s*t,?_⟩
    rw [P,ContinuousLinearMap.comp_apply,hs,map_smul,H.split,ht,smul_smul,theta,if_pos hn,hd,
      show φ (n+1) - (φ (n+1)-φ n+bend ρ (theta ρ δ m n)) =
        φ n-bend ρ (theta ρ δ m n) by ring]

theorem length_ratio (h₀ : a ≠ 0) (n : ℕ) (hn : m ≤ n) :
    ‖S.P (n+1) a‖^2 / ‖S.P n a‖^2 = factor ρ (theta ρ δ m n) := by
  obtain ⟨t,ht⟩ := follows H hm hd ha n hn
  rw [div_eq_iff (pow_ne_zero 2 (H.nonzero n h₀).ne'),P,ContinuousLinearMap.comp_apply,
    ht,H.split,squeeze_norm _ _ (H.unit n),real_inner_smul_right,unit_pair,
    norm_smul,unit_length,Real.norm_eq_abs,mul_one,sq_abs,factor]
  rw [mul_pow,cos_sq']
  ring

assert_kernel_only follows
assert_kernel_only length_ratio
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
