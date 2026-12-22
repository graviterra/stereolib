import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sharp bound for the log-sum-exp cost of rounding one coordinate

The cost is at most log(cosh a) for inputs in [-2a, 2a], uniformly in
the fractional part. The reduction to half-integral rounding uses convexity
of sinh on the positive half-line.
-/

noncomputable section
namespace Replication.Margin
open Finset Real

private lemma sinh_scale {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    sinh (t * x) ≤ t * sinh x := by
  have hc : ConvexOn ℝ (Set.Ici 0) sinh := by
    apply convexOn_of_deriv2_nonneg' (convex_Ici _) differentiable_sinh.differentiableOn
    · rw [Real.deriv_sinh]
      exact differentiable_cosh.differentiableOn
    intro y hy
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Real.deriv_sinh, Real.deriv_cosh]
    exact sinh_nonneg_iff.mpr hy
  have h := hc.2 (show x ∈ Set.Ici (0 : ℝ) from hx) Set.self_mem_Ici ht
    (sub_nonneg.mpr ht') (show t + (1 - t) = 1 by ring)
  simpa using h

private lemma prod_sinh {a r s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (he : r + s = 1) (hl : r ≤ s) :
    (2 * r * sinh a) * (2 * s * sinh a) ≤ sinh (2*a*r) * sinh (2*a*s) := by
  let t := s-r
  have ht : 0 ≤ t := sub_nonneg.mpr hl
  have ht' : t ≤ 1 := by unfold t; linarith
  have h := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (mul_nonneg ht ha.le))
    (sinh_scale ha.le ht ht') 2
  have heq : sinh (2*a*r) * sinh (2*a*s) = sinh a ^ 2 - sinh (t*a) ^ 2 := by
    rw [show 2*a*r = a - t*a by unfold t; linear_combination a * he,
        show 2*a*s = a + t*a by unfold t; linear_combination a * he,
        sinh_sub, sinh_add]
    ring_nf
    rw [cosh_sq, cosh_sq]
    ring
  rw [heq, show (2 * r * sinh a) * (2 * s * sinh a) =
    sinh a ^ 2 - (t * sinh a)^2 by unfold t; linear_combination ((r + s + 1) * sinh a ^ 2) * he]
  exact sub_le_sub_left h _

private def scale (a t : ℝ) : ℝ := sinh (2*a*t) / (2*t*sinh a)

private lemma scale_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < scale a t := by
  unfold scale
  positivity

private lemma scale_logs_ordered {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (he : r + s = 1) (hl : r ≤ s) :
    0 ≤ r * log (scale a r) + s * log (scale a s) := by
  have hprod : 1 ≤ scale a r * scale a s := by
    unfold scale
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
    exact prod_sinh ha hr he hl
  have hle : scale a r ≤ scale a s := by
    have h := sinh_scale (show 0 ≤ 2*a*s by positivity) (div_nonneg hr.le hs.le)
      ((div_le_one hs).mpr hl)
    rw [show r/s * (2*a*s) = 2*a*r by field_simp] at h
    unfold scale
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (r/s * sinh (2*a*s)) * (2*s*sinh a) := by gcongr
      _ = _ := by field_simp
  have hn := log_nonneg hprod
  rw [log_mul (scale_pos ha hr).ne' (scale_pos ha hs).ne'] at hn
  have hlog := log_le_log (scale_pos ha hr) hle
  nlinarith [mul_nonneg hr.le hn, mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ log (scale a s) by linarith)]

private lemma weighted_logs {a r s x y : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (he : r + s = 1) (hx : 0 < x) (hy : 0 < y) :
    r * log x + s * log y ≤
      log ((sinh (2*a*r)*x + sinh (2*a*s)*y)/(2*sinh a)) := by
  have nc : 0 ≤ r * log (scale a r) + s * log (scale a s) := by
    rcases le_total r s with hl|hl
    · exact scale_logs_ordered ha hr hs he hl
    rw [add_comm]
    exact scale_logs_ordered ha hs hr ((add_comm _ _).trans he) hl
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show scale a r*x ∈ Set.Ioi (0 : ℝ) from mul_pos (scale_pos ha hr) hx)
    (show scale a s*y ∈ Set.Ioi (0 : ℝ) from mul_pos (scale_pos ha hs) hy)
    hr.le hs.le he
  simp only [smul_eq_mul] at h
  rw [log_mul (scale_pos ha hr).ne' hx.ne', log_mul (scale_pos ha hs).ne' hy.ne'] at h
  have e : r * (scale a r*x) + s * (scale a s*y) =
      (sinh (2*a*r)*x + sinh (2*a*s)*y)/(2*sinh a) := by
    unfold scale
    field_simp
  rw [e] at h
  linarith only [h, nc]

private lemma exp_chord {b : ℝ} (hb : |b| ≤ 1) (x : ℝ) :
    exp (b*x) ≤ cosh x + b*sinh x := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (show 0 ≤ (1+b)/2 by linarith [(abs_le.mp hb).1])
    (show 0 ≤ (1-b)/2 by linarith [(abs_le.mp hb).2]) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1+b)/2*x + (1-b)/2*(-x) = b*x by ring] at h
  rw [cosh_eq, sinh_eq]
  linarith only [h]

private lemma chord_pair {a r s b : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (he : r + s = 1) (hb : |b| ≤ 1) (x : ℝ) :
    sinh (2*a*r)*exp (x+2*a*b*s) + sinh (2*a*s)*exp (x-2*a*b*r) ≤
      (2*sinh a*cosh a)*exp x := by
  rw [show x+2*a*b*s = x + b*(2*a*s) by ring, show x-2*a*b*r = x + b*(-(2*a*r)) by ring,
    exp_add, exp_add]
  calc
    _ ≤ sinh (2*a*r)*(exp x*(cosh (2*a*s)+b*sinh (2*a*s))) +
        sinh (2*a*s)*(exp x*(cosh (-(2*a*r))+b*sinh (-(2*a*r)))) := by
          gcongr <;> exact exp_chord hb _
    _ = _ := by
      have e : 2*sinh a*cosh a = sinh (2*a*r) * cosh (2*a*s) + cosh (2*a*r) * sinh (2*a*s) := by
        rw [← sinh_add, ← sinh_two_mul, ← mul_add, he, mul_one]
      rw [cosh_neg, sinh_neg, e]
      ring

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def potential (x : ι → ℝ) : ℝ := log (∑ i, exp (x i))

/-- The log-sum-exp cost of rounding one coordinate in expectation.
The shifts are centered and the rounding has mean zero. -/
theorem round_cost {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (he : r + s = 1) (x b : ι → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    r * potential (fun i => x i + 2*a*b i*s) +
    s * potential (fun i => x i - 2*a*b i*r) ≤ potential x + log (cosh a) := by
  have pos (z : ι → ℝ) : 0 < ∑ i, exp (z i) :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  unfold potential
  refine (weighted_logs ha hr hs he (pos _) (pos _)).trans ?_
  rw [← log_mul (pos x).ne' (cosh_pos a).ne']
  have ht := sum_le_sum (s := univ) (fun i _ => chord_pair ha hr hs he (hb i) (x i))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at ht
  apply log_le_log
  · exact div_pos (add_pos (mul_pos (by positivity) (pos _)) (mul_pos (by positivity) (pos _)))
      (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact ht.trans_eq (by ring)

/-- At each step choose a rounding that controls the score potential
and the square of the error in the total count together. -/
theorem choose_step {a k r : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hr : 0 ≤ r) (hr' : r < 1)
    (x b : ι → ℝ) (hb : ∀ i, |b i| ≤ 1) (t : ℝ) :
    ∃ c : ℕ, c ≤ 1 ∧
      potential (fun i => x i + 2*a*b i*((c : ℝ) - r)) + k*(t+((c : ℝ) - r))^2 ≤
      potential x + k*t^2 + (log (cosh a) + k/4) := by
  rcases eq_or_lt_of_le hr with h|h
  · refine ⟨0, by decide, ?_⟩
    rw [← h]
    simp only [Nat.cast_zero, sub_self, mul_zero, add_zero]
    exact le_add_of_nonneg_right (add_nonneg (log_nonneg (one_le_cosh a)) (by positivity))
  have hs : 0 < 1-r := by linarith
  have cost := round_cost ha h hs (by ring) x b hb
  have variance : k*(r*(t+(1-r))^2 + (1-r)*(t-r)^2) ≤ k*(t^2+1/4) := by
    apply mul_le_mul_of_nonneg_left _ hk
    nlinarith [sq_nonneg (r-1/2)]
  by_cases good : potential (fun i => x i + 2*a*b i*(1-r)) + k*(t+(1-r))^2 ≤
      potential x + k*t^2 + (log (cosh a) + k/4)
  · exact ⟨1, by decide, by simpa only [Nat.cast_one] using good⟩
  refine ⟨0, by decide, ?_⟩
  simp only [Nat.cast_zero, zero_sub, mul_neg, ← sub_eq_add_neg]
  apply le_of_mul_le_mul_left _ hs
  linarith only [cost, variance, mul_lt_mul_of_pos_left (lt_of_not_ge good) h]

/-- Two opposite entries at a half-integral remainder attain the bound. -/
theorem round_cost_attained (a : ℝ) :
    ∃ b : Bool → ℝ, (∀ i, |b i| ≤ 1) ∧
      (1/2 : ℝ) * potential (fun i => 0 + 2*a*b i*(1/2)) +
      (1/2 : ℝ) * potential (fun i => 0 - 2*a*b i*(1/2)) =
        potential (fun _ : Bool => 0) + log (cosh a) := by
  refine ⟨fun i => if i then 1 else -1, fun i => ?_, ?_⟩
  · cases i <;> norm_num
  simp only [potential, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
    exp_zero, zero_add, zero_sub, mul_one, mul_neg, neg_mul, neg_neg,
    show 2*a*(1/2) = a by ring]
  rw [← log_mul (show (1:ℝ)+1 ≠ 0 by norm_num) (cosh_pos a).ne',
      show (1+1)*cosh a = exp a + exp (-a) by rw [cosh_eq]; ring,
      add_comm (exp (-a)) (exp a)]
  ring

#print axioms round_cost
#print axioms round_cost_attained
#print axioms choose_step

end Replication.Margin
