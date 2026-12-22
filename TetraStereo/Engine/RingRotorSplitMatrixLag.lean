import TetraStereo.Engine.RingRotorSplitMatrixEnvelope

/-! # Linearized theta and cubic tracking on the slowly turning tail -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

def linear (ρ : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => δ n + ρ*linear ρ δ n

def theta (ρ : ℝ) (δ : ℕ → ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if m ≤ n then δ n + bend ρ (theta ρ δ m n) else 0

lemma lag_start (ρ : ℝ) (δ : ℕ → ℝ) (m : ℕ) : theta ρ δ m m = 0 := by
  cases m with
  | zero => rfl
  | succ n => simp [theta]

namespace Guide
variable (G : Guide ρ δ)

theorem linear_bound (n : ℕ) : |linear ρ δ n| ≤ G.g n := by
  induction n with
  | zero => simpa only [linear,abs_zero] using (G.pos 0).le
  | succ n ih =>
    rw [linear]
    refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (G.absorb n))
    rw [abs_mul,abs_of_pos G.hρ]
    exact mul_le_mul (le_add_of_nonneg_right G.hc.le) ih (abs_nonneg _) (by linarith [G.hρ,G.hc])

def Ready (m : ℕ) := ∀ n, m ≤ n → G.g n ≤ 1/2 ∧ (G.g n)^2 ≤ G.c

theorem start : ∃ m, G.Ready m := by
  have hs := G.small.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hs
  exact eventually_atTop.mp ((G.small.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    (hs.eventually (ge_mem_nhds G.hc)))

variable {G} {m : ℕ} (hm : G.Ready m)
include hm

theorem lag_bound (n : ℕ) : |theta ρ δ m n| ≤ G.g n := by
  induction n with
  | zero => simpa only [theta,abs_zero] using (G.pos 0).le
  | succ n ih =>
    rw [theta]
    split_ifs with h
    · refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (G.absorb n))
      have hb := bend_bound G.hρ G.hr (ih.trans (hm n h).1)
      have hu := (abs_sub_abs_le_abs_sub (bend ρ (theta ρ δ m n)) (ρ * theta ρ δ m n)).trans hb
      rw [abs_mul,abs_of_pos G.hρ] at hu
      have ht := pow_le_pow_left₀ (abs_nonneg _) ih 3
      nlinarith [mul_le_mul_of_nonneg_left ih G.hρ.le,
        mul_le_mul_of_nonneg_right (hm n h).2 (G.pos n).le]
    · simpa using (G.pos (n+1)).le

theorem tracking : ∃ D : ℝ, 0 < D ∧ ∀ n, m ≤ n →
    |theta ρ δ m n - linear ρ δ n| ≤ D * G.g n^3 := by
  have hq := sub_pos.mpr G.cube
  have hg := G.pos m
  let D := max (1/(G.q^3-ρ)) (|linear ρ δ m| / G.g m^3)
  have hD : 0 < D := (one_div_pos.mpr hq).trans_le (le_max_left _ _)
  have hc : 1 ≤ D * (G.q^3-ρ) :=
    (div_le_iff₀ hq).mp (le_max_left _ _)
  refine ⟨D,hD,fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    rw [lag_start,zero_sub,abs_neg]
    exact (div_le_iff₀ (pow_pos hg 3)).mp (le_max_right _ _)
  | succ n hn ih =>
    have hb := lag_bound hm n
    have hu := (bend_bound G.hρ G.hr (hb.trans (hm n hn).1)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hb 3)
    rw [theta,if_pos hn,linear,add_sub_add_left_eq_sub]
    have he := abs_sub_le (bend ρ (theta ρ δ m n)) (ρ*theta ρ δ m n) (ρ*linear ρ δ n)
    rw [← mul_sub,abs_mul,abs_of_pos G.hρ] at he
    refine (he.trans (add_le_add hu (mul_le_mul_of_nonneg_left ih G.hρ.le))).trans ?_
    have hl := pow_le_pow_left₀ (mul_pos G.hq (G.pos n)).le (G.step n) 3
    rw [mul_pow] at hl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hD.le)
    nlinarith [mul_le_mul_of_nonneg_right hc (pow_pos (G.pos n) 3).le]

assert_kernel_only tracking
end Guide
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
