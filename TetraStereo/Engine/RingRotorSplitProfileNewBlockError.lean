import TetraStereo.Engine.RingRotorSplitProfileNewBlock

/-!
# Uniform errors of the two three-block cost models

Each error is a sum of five explicit nonnegative ratios. Only the two
endpoints of the log-noise window enter the bound.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
namespace Block
open Response

variable {A B C p q r x y z t u v : ℝ}

private theorem loss_bound (hp : 0 ≤ p) (hu : 0 ≤ u) (h : u ≤ v) :
    u-p*v*v ≤ shunt p u := by
  have hl : u-p*u*u ≤ shunt p u := by
    rw [shunt,le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ p^2*u^3 by positivity]
  exact le_trans (sub_le_sub_left (mul_le_mul (mul_le_mul_of_nonneg_left h hp)
    h hu (mul_nonneg hp (hu.trans h))) u) hl

private theorem rise_loss (hA : 0 ≤ A) (hC : 0 < C) (hp : 0 ≤ p)
    (hq : 0 < q) (hr : 0 ≤ r) :
    A+q⁻¹-((r+C⁻¹)*q⁻¹ + p*(A+q⁻¹))*(A+q⁻¹) ≤ shunt p (A+shunt (q+r) C) := by
  have he : shunt (q+r) C = shunt (r+C⁻¹) q⁻¹ := by
    rw [shunt,shunt]
    field_simp
    ring
  rw [he]
  have hs : 0 ≤ r+C⁻¹ := by positivity
  have hm : 0 ≤ q⁻¹ := by positivity
  have hn : shunt (r+C⁻¹) q⁻¹ ≤ q⁻¹ :=
    div_le_self hm (le_add_of_nonneg_right (mul_nonneg hs hm))
  refine le_trans ?_ (loss_bound hp (add_nonneg hA (Response.nonneg hs hm))
    (add_le_add le_rfl hn))
  linarith only [loss_bound hs hm le_rfl,show 0 ≤ (r+C⁻¹)*q⁻¹*A by positivity]

theorem rise_rel (a : Stage A p x y) (b : Stage B q y z) (c : Stage C r z t)
    (hA : 0 < A) (hC : 0 < C) (hq : 0 < q) :
    |x/(A+q⁻¹) - 1| ≤ B/A + (r+C⁻¹)*q⁻¹ + p*(A+q⁻¹) := by
  obtain ⟨lo,hi⟩ := rise a b c hq
  have hD : 0 < A+q⁻¹ := by positivity
  have hb := b.w
  have hp := a.q₀
  have hr := c.q₀
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hD]
    linarith only [(rise_loss a.w hC hp hq hr).trans lo,
      show 0 ≤ B/A*(A+q⁻¹) by positivity]
  · rw [sub_le_iff_le_add,div_le_iff₀ hD]
    have hh : B ≤ B/A*(A+q⁻¹) := by
      rw [mul_add,div_mul_cancel₀ _ hA.ne']
      exact le_add_of_nonneg_right (by positivity)
    linarith only [hi,hh,show 0 ≤ (r+C⁻¹)*q⁻¹*(A+q⁻¹) by positivity,
      show 0 ≤ p*(A+q⁻¹)*(A+q⁻¹) by positivity]

private theorem fall_upper (hp : 0 ≤ p) (hB : 0 < B) (hu : 0 ≤ u) :
    shunt p (B+u) ≤ (1+u/B) * shunt p B := by
  have he : (1+u/B) * shunt p B = (B+u)/(1+p*B) := by
    rw [shunt,← mul_div_assoc,add_mul,one_mul,div_mul_cancel₀ _ hB.ne']
  rw [he]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) hp))

theorem fall_rel (a : Stage A p x y) (b : Stage B q y z) (c : Stage C r z t)
    (hB : 0 < B) (hr : 0 < r) :
    |x/shunt p B - 1| ≤ A/B + A*p + (C+r⁻¹)/B + q*B := by
  obtain ⟨lo,hi⟩ := fall a b c hr
  have ha := a.w
  have hc := c.w
  have hp := a.q₀
  have hq := b.q₀
  have hf : 0 < shunt p B := by unfold shunt; positivity
  have hm : shunt p B ≤ B :=
    div_le_self hB.le (le_add_of_nonneg_right (mul_nonneg hp hB.le))
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hf]
    rw [add_comm p,← join hq hp hB.le] at lo
    linarith only [(loss_bound hq hf.le le_rfl).trans lo,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hq) hf.le,
      show 0 ≤ (A/B+A*p+(C+r⁻¹)/B)*shunt p B by positivity]
  · rw [sub_le_iff_le_add,div_le_iff₀ hf]
    rw [add_assoc B] at hi
    have ha' : (A/B + A*p)*shunt p B = A := by
      rw [shunt]
      field_simp
    linarith only [hi,ha',fall_upper hp hB (show 0 ≤ C+r⁻¹ by positivity),
      show 0 ≤ q*B*shunt p B by positivity]

/-- The error bounds are in terms of direct sums A,B,C and unscaled
resistances P,Q,R. The log-noise window is [l,h]. -/
def error (up : Bool) (A B C P Q R l h : ℝ) :=
  if up then B/A + (R/Q + exp (2*h)/Q/C) + (P/exp (2*l)*A + P/Q)
  else A/B + A*(P/exp (2*l)) + (C+exp (2*h)/R)/B + Q/exp (2*l)*B

variable {P Q R l h s : ℝ}

theorem relative (up : Bool)
    (a : Stage A (P/exp (2*s)) x y) (b : Stage B (Q/exp (2*s)) y z)
    (c : Stage C (R/exp (2*s)) z t) (hs : s ∈ Icc l h)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) :
    |x/cost up (if up then A else B) (if up then Q else P) s - 1| ≤
      error up A B C P Q R l h := by
  have hl := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.1 (by norm_num : (0:ℝ) ≤ 2))
  have hh := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0:ℝ) ≤ 2))
  have hp := div_le_div_of_nonneg_left hP.le (exp_pos _) hl
  have hq := div_le_div_of_nonneg_left hQ.le (exp_pos _) hl
  cases up
  · simp only [Bool.false_eq_true,if_false,cost,error,inv_div]
    have he : (B⁻¹+P/exp (2*s))⁻¹ = shunt (P/exp (2*s)) B := by
      rw [shunt]
      field_simp
    rw [he]
    refine (fall_rel a b c hB (by positivity)).trans ?_
    rw [inv_div]
    exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hA.le))
      (div_le_div_of_nonneg_right (add_le_add le_rfl
        (div_le_div_of_nonneg_right hh hR.le)) hB.le)) (mul_le_mul_of_nonneg_right hq hB.le)
  · simp only [if_true,cost,error]
    have hx := rise_rel a b c hA hC (by positivity)
    have he : (R/exp (2*s)+C⁻¹) * (Q/exp (2*s))⁻¹ = R/Q + exp (2*s)/Q/C := by
      field_simp
    have hf : P/exp (2*s)*(A+(Q/exp (2*s))⁻¹) = P/exp (2*s)*A+P/Q := by
      field_simp
    rw [he,hf,inv_div] at hx
    exact hx.trans (add_le_add (add_le_add le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hQ.le) hC.le)))
      (add_le_add (mul_le_mul_of_nonneg_right hp hA.le) le_rfl))

assert_kernel_only relative
assert_kernel_only rise_rel
assert_kernel_only fall_rel
end Block
end TetraStereo.Engine.RingSaddle.Profile
end
