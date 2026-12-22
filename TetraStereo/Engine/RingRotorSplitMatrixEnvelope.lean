import TetraStereo.Engine.RingRotorSplitMatrixAngle

/-! # One fourth-power summable envelope controls both linear and nonlinear lags -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

def envelope (q c : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => max (q*envelope q c δ n) (|δ n| / c)

structure Guide (ρ : ℝ) (δ : ℕ → ℝ) where
  q : ℝ
  c : ℝ
  g : ℕ → ℝ
  hρ : 0 < ρ
  hr : ρ < 1
  hq : 0 < q
  hc : 0 < c
  hc' : c < 1
  lag : ρ+c ≤ (1-c)*q
  cube : ρ < q^3
  pos : ∀ n, 0 < g n
  step : ∀ n, q*g n ≤ g (n+1)
  turn : ∀ n, |δ n| ≤ c*g (n+1)
  summ : Summable (fun n => g n^4)

theorem exists_guide (hp : 0 < ρ) (hr : ρ < 1)
    (hd : Summable (fun n => |δ n|^4)) : Nonempty (Guide ρ δ) := by
  let q := (ρ+3)/4
  let c := (q-ρ)/2
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := by unfold q; linarith
  have hc : 0 < c := by unfold c q; linarith
  have hc' : c < 1 := by unfold c; linarith
  have hl : ρ+c ≤ (1-c)*q := by nlinarith [show 2*c = q-ρ by unfold c; ring]
  have hh : ρ < q^3 := by
    have he : 4*q=ρ+3 := by unfold q; ring
    nlinarith [mul_nonneg (sq_nonneg (q-1)) (show 0 ≤ q+2 by linarith)]
  let g := envelope q c δ
  have hg (n : ℕ) : 0 < g n := by
    induction n with
    | zero => exact one_pos
    | succ n ih => exact (mul_pos hq ih).trans_le (le_max_left _ _)
  refine ⟨q,c,g,hp,hr,hq,hc,hc',hl,hh,hg,fun n => le_max_left _ _,fun n => ?_,?_⟩
  · rw [mul_comm c,← div_le_iff₀ hc]
    exact le_max_right _ _
  have h (n : ℕ) : g (n+1)^4 ≤ q^4*g n^4 + |δ n|^4/c^4 := by
    change (max (q*g n) (|δ n| / c))^4 ≤ _
    rw [← mul_pow,← div_pow]
    rcases le_total (q*g n) (|δ n|/c) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  have hq4 : 0 < 1-q^4 := sub_pos.mpr (pow_lt_one₀ hq.le hq' (by decide))
  have hs := hd.div_const (c^4)
  refine summable_of_sum_range_le (c := (1 + ∑' n, |δ n|^4/c^4)/(1-q^4))
    (fun _ => by positivity) fun N => ?_
  have ht := sum_le_sum (s := range N) fun n _ => h n
  rw [sum_add_distrib,← mul_sum] at ht
  have hk := sum_range_succ' (fun n => g n^4) N
  rw [sum_range_succ] at hk
  have hu := hs.sum_le_tsum (range N) (fun _ _ => by positivity)
  rw [le_div_iff₀ hq4]
  have hz : g 0 = 1 := rfl
  rw [hz,one_pow] at hk
  nlinarith [show 0 ≤ g N^4 by positivity]

namespace Guide
variable (G : Guide ρ δ)

theorem small : Tendsto G.g atTop (𝓝 0) := by
  have ht := G.summ.tendsto_atTop_zero.sqrt.sqrt
  simpa only [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq (G.pos _).le,Real.sqrt_zero] using ht

theorem absorb (n : ℕ) : |δ n| + (ρ+G.c)*G.g n ≤ G.g (n+1) := by
  have hh := mul_le_mul_of_nonneg_right G.lag (G.pos n).le
  have hs := mul_le_mul_of_nonneg_left (G.step n) (sub_nonneg.mpr G.hc'.le)
  linarith [G.turn n]

end Guide
assert_kernel_only exists_guide
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
